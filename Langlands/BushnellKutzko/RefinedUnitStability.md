# Conjugation-stable subgroups containing the units of a coarser chain

Module: `Langlands.BushnellKutzko.RefinedUnitStability`.

Let `K` be a nonarchimedean local field, `V` a finite-dimensional `K`-vector space, and `M`, `L`
two `𝒪_K`-lattice chains in `V` such that every lattice of `M` is a lattice of `L`. Write `U¹(M)`,
`U¹(L)` for the depth-one unit groups.

## Statements

- `LatticeChain.splits_of_refinement`: a family of vectors splitting `L` also splits `M`.
- `LatticeChain.single_mem_endFiltration`: in a basis splitting `L`, the endomorphism with the
  single matrix entry `x_{ij}` of a filtered endomorphism `x ∈ 𝔓_L^n` again lies in `𝔓_L^n`.
- `LatticeChain.single_diag_mem_endFiltration_one`: an endomorphism whose matrix is a single
  diagonal entry and which lies in `𝔓_L^n` for some `n ≥ 1` lies in `𝔓_M`, provided the basis
  splits both chains.
- `LatticeChain.uniformizerDiagonalUnit`: the diagonal unit multiplying one basis vector by a
  uniformizer `π` and fixing the others.
- `LatticeChain.conj_single_mem_endFiltration`: conjugating a single off-diagonal entry
  `T ∈ 𝔓_L^n` at position `(i, j)` by the uniformizer diagonal unit at `j` gives the entry
  multiplied by `π`, which lies in `𝔓_L^{n+1}`.
- `LatticeChain.unitFiltration_one_le_of_conj_stable`: let `N` be a subgroup of `Aut_K(V)`
  containing `U¹(M)` such that, whenever `x` and `y⁻¹ x y` lie in `U¹(L)` and `y⁻¹ x y ∈ N`,
  also `x ∈ N`. Then `U¹(L) ≤ N`.

## Origin and proof

The last statement is used, for `K = E = F[β]` and the chains of hereditary `𝔬_E`-orders
`𝔅₁ ⊇ 𝔅₂`, as a replacement for the representation-theoretic argument behind BK93 (5.1.18),
printed p. 164 (Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups*,
1993): a character of `U¹(𝔅₂)` that is trivial on `U¹(𝔅₁)` and intertwined by all of
`Aut_E(V)` is trivial. The elementary-matrix argument is not the one printed there; it is
internal to this development.

The proof chooses a uniformizer and a basis splitting `L`; it also splits `M`. A level `m ≥ 1`
with `U^m(L) ≤ U¹(M)` exists by the published comparison of filtrations. One shows
`U^k(L) ≤ N` by descending induction on `k` from `m` to `1`. Given `U^{k+1}(L) ≤ N` and
`x ∈ U^k(L)`, the class of `x` under the homomorphism `U^k(L) → 𝔓_L^k / 𝔓_L^{k+1}`,
`g ↦ [g - 1]`, is the sum of the classes of the units `1 + T_{ij}`, where `T_{ij}` is the
`(i, j)` entry of `x - 1`. Each `1 + T_{ij}` lies in `N`. For `i = j`, the entry has positive
valuation, so `1 + T_{ii} ∈ U¹(M)`. For `i ≠ j`, conjugating by the uniformizer diagonal unit
at `j` lands in `U^{k+1}(L) ≤ N`, and the stability hypothesis applies. Hence the class of `x`
lies in the image of `N ∩ U^k(L)`, and `x ∈ N` because the kernel `U^{k+1}(L)` lies in `N`.
