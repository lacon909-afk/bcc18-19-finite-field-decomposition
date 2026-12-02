import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Logic.Equiv.Sum

open Function
open Polynomial

namespace BCC1819

/-- Evaluation at distinct nodes gives all assignments exactly once. -/
noncomputable def fieldEvaluation {I F : Type*} [Fintype I] [Field F]
    (node : I → F) (distinct : Injective node) :
    degreeLT F (Fintype.card I) ≃ (I → F) := by
  classical
  let indices : {i : I // i ∈ (Finset.univ : Finset I)} ≃ I :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [Finset.card_univ] using
    (Lagrange.funEquivDegreeLT (s := Finset.univ) (v := node)
      distinct.injOn).toEquiv.trans (Equiv.arrowCongr indices (Equiv.refl F))

/-- Interpolation over a product of fields takes place in every factor separately. -/
noncomputable def productEvaluation {I J : Type*} [Fintype I]
    (K : J → Type*) [∀ j, Field (K j)]
    (node : ∀ j, I → K j) (distinct : ∀ j, Injective (node j)) :
    (∀ j, degreeLT (K j) (Fintype.card I)) ≃ (I → ∀ j, K j) :=
  (Equiv.piCongrRight fun j => fieldEvaluation (node j) (distinct j)).trans
    (Equiv.piComm (fun (j : J) (_ : I) => K j))

/-- The second endpoint's distinguished coordinate is forced by the difference.
All first-endpoint coordinates and all other second-endpoint coordinates are free. -/
def differenceFiber {D R : Type*} [DecidableEq D] [AddGroup R]
    (left right : D) (gap : R) :
    ((D → R) × ({d : D // d ≠ right} → R)) ≃
      {p : (D → R) × (D → R) // p.2 right - p.1 left = gap} where
  toFun p := ⟨(p.1, fun d => if h : d ≠ right then p.2 ⟨d, h⟩ else gap + p.1 left),
    by simp⟩
  invFun p := (p.1.1, fun d => p.1.2 d.1)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext d
      simp only [dif_pos d.property]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext d
      by_cases h : d = right
      · subst d
        exact (dif_neg (not_not_intro rfl)).trans (sub_eq_iff_eq_add.mp p.property).symm
      · exact dif_pos h

/-- Recover a pair of endpoints from interpolation values indexed by their
distinct evaluation nodes. The offsets record the affine coordinate shifts. -/
noncomputable def edgeEvaluation {I J D : Type*} [Fintype I] [DecidableEq D]
    (K : J → Type*) [∀ j, Field (K j)]
    (node : ∀ j, I → K j) (distinct : ∀ j, Injective (node j))
    (left right : D) (gap : ∀ j, K j)
    (slots : I ≃ D ⊕ {d : D // d ≠ right})
    (offset : I → ∀ j, K j) :
    (∀ j, degreeLT (K j) (Fintype.card I)) ≃
      {p : (D → ∀ j, K j) × (D → ∀ j, K j) // p.2 right - p.1 left = gap} := by
  let translated : (I → ∀ j, K j) ≃ (I → ∀ j, K j) :=
    { toFun := fun value => value + offset
      invFun := fun value => value - offset
      left_inv := fun value => add_sub_cancel_right value offset
      right_inv := fun value => sub_add_cancel value offset }
  exact (productEvaluation K node distinct).trans (translated.trans
    ((Equiv.arrowCongr slots (Equiv.refl (∀ j, K j))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (differenceFiber left right gap))))

/-- Once the difference is fixed, indexing by occurrences and local parameters
gives every endpoint pair once. -/
def assembleFibers {I X R : Type*} {P : I → Type*}
    (label : I ≃ R) (diff : X → R)
    (localLift : ∀ i, P i ≃ {x : X // diff x = label i}) :
    (Σ i, P i) ≃ X :=
  (Equiv.sigmaCongr label localLift).trans (Equiv.sigmaFiberEquiv diff)

theorem exactEdgeCover {I X R : Type*} {P : I → Type*}
    (label : I ≃ R) (diff : X → R)
    (localLift : ∀ i, P i ≃ {x : X // diff x = label i}) (x : X) :
    ∃! s : Σ i, P i, (localLift s.1 s.2).1 = x := by
  let assembly := assembleFibers label diff localLift
  refine ⟨assembly.symm x, assembly.apply_symm_apply x, ?_⟩
  intro s hs
  exact assembly.injective (hs.trans (assembly.apply_symm_apply x).symm)

end BCC1819


