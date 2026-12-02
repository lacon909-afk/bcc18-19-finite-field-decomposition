# A finite-field construction for BCC18.19

Keith Edwards asked in 2001 whether every finite $r$-partite graph $H$ decomposes some balanced complete $r$-partite graph. For $r\ge 2$ and $E(H)\ne\varnothing$, the answer is yes. If $H$ is edgeless and the host has at least two nonempty parts, its edges cannot be covered by copies of $H$.

The construction starts from an equal-multiplicity cover of a finite base graph. It partitions the edges over each base edge by a difference of two endpoint coordinates. Interpolation over a product of finite fields gives an exact edge decomposition inside each difference class. With base maximum degree $D$, cover multiplicity $L_0>1$, and $2^a\ge D|V(H)|$, the construction gives clone size $L_0^{aD}$. For the original question, take a balanced complete base whose part size is the largest color class of $H$.

The existence statement already follows from Keevash's complete partite blow-up theorem by symmetrizing the template. The paper gives a separate constructive proof and attributes the polynomial-evaluation ingredient to Bush.

[Edwards's conference problem](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/bccp18.pdf#page=13) · [Keevash, Theorem 3.3](https://arxiv.org/pdf/1807.05770#page=8) · [Bush, 1952](https://doi.org/10.1214/aoms/1177729387)

## Proof and verification

- [Full proof in Chinese](BCC1819.pdf)
- [LuaLaTeX source](BCC1819.tex)
- [Lean certificate for the interpolation and edge coverage](BCC1819.lean)

The Lean file checks interpolation in each field, the endpoint-pair bijection for a fixed difference, and the unique recovery of an occurrence and parameter from an edge. The graph construction and the equal-multiplicity cover are proved in the paper. Run `lake env lean BCC1819.lean` in a Lean 4.21.0 project with Mathlib v4.21.0.

## 中文摘要

任意至少有一条边的有限 $r$ 部图，都能把某个等部完全 $r$ 部图逐边分解。构造用坐标差分配宿主边，再用有限域插值保证每条边恰好出现一次。文中同时交代 Keevash 定理给出的已有存在性结果。

