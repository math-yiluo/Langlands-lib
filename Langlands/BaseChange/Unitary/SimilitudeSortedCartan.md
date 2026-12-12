# Sorted Cartan representatives and triangularity for unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeSortedCartan` refines the Cartan
decomposition `SimilitudeModel.cartan` (module `SimilitudeCartan`) of an unramified unitary
similitude group `C : SimilitudeModel S n`. The refinement chooses the diagonal representative
of a double coset of the hyperspecial level `K` so that its diagonal orders decrease at every
index. For such a sorted representative it proves the triangularity bound of the Cartan
decomposition with respect to the unitriangular radical `N`, stated with suffix sums of the
diagonal orders.

Here `C.G` is the similitude group, `C.T` its diagonal subgroup, `C.K.subgroup` the hyperspecial
level and `C.N` the upper unitriangular radical. The index set `C.unitary.W` carries the
involution `C.unitary.bar` induced by the conjugation of the coefficients. At an index `w`,
`C.matrixUnit g` gives the matrix of `g` over the local field `C.unitary.B w`, and
`C.diagonalOrd t w j` is the order of the `j`-th diagonal entry of `t ∈ C.T` there.

## Mathematical origin

Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I (1979), §4.2, states
the Satake isomorphism as Theorem 4.1 (printed p. 147). Part (C) of its proof (printed p. 148)
shows that the Satake map is bijective. By the Cartan
decomposition the characteristic functions of the double cosets `K · ord_M(λ) · K`, `λ ∈ Λ⁻`,
form a basis of the spherical Hecke algebra, and every element of `Λ` is conjugate under the
Weyl group `W` to a unique element of `Λ⁻`. Formula (26) writes the coefficient `c(λ, λ')` with
the measure of `Km'K ∩ NmK`. Cartier then notes that `Km'K ∩ NmK` is empty unless `λ' - λ` is a
nonnegative linear combination of positive roots. That is the triangularity of the
coefficients `c(λ, λ')`.

This module implements both ingredients in matrix coordinates. The Weyl group acts on the
diagonal through permutations, and the module realizes these permutations by points of the
hyperspecial level that are permutation matrices. So the dominant chamber becomes "decreasing
diagonal orders at every index". In place of the order defined by the positive roots, the
module compares the suffix sums `SatakeAlgebra.suffixSum` (module `TriangularMinors`) of the
diagonal orders at each index. The triangularity bound follows from the bound on principal minors of triangular
products `SatakeAlgebra.sum_emb_ge_of_triangular` of the same module.

## Sorting integer vectors

- `positionWeight g = ∑ⱼ j · g(j)` for `g : Fin n → ℤ`. `positionWeight_comp_swap` computes
  the effect of a transposition: the weight changes by `(a - b)(g(b) - g(a))`.
- `exists_perm_antitone_comp`: every `f : Fin n → ℤ` has a permutation `σ` with `f ∘ σ`
  decreasing (by `Tuple.sort`).
- `swap_apply_rev`, `eq_of_rev_eq_self`: a transposition conjugated by the reversal
  `j ↦ j.rev` is the transposition of the reversed points, and the reversal has at most one fixed
  point.
- `exists_perm_rev_antitone_comp`: if `f(j) + f(rev j)` is a constant `v`, then some permutation
  `σ` commuting with the reversal makes `f ∘ σ` decreasing. Among the permutations commuting
  with the reversal, take one of minimal `positionWeight (f ∘ σ)`. If `f(σ a) < f(σ b)` for some
  `a < b`, then composing with a transposition that commutes with the reversal, or with the
  product of two such transpositions, lowers the weight. The hypothesis on `f` is used to
  compare the values at the reversed positions.
- `suffixSum_sub_eq` peels the entry at position `i` off a suffix sum, and
  `eq_of_forall_suffixSum_eq` concludes that an integer vector is determined by its suffix sums
  `suffixSum f j`, `j ≤ n`.

## Valuations

Two private lemmas express membership in the integers and the normalized discrete valuation
`discreteValuation x = exp(-ord x)` of a nonzero `x` in a local field `LocalFieldData`.

## Diagonal orders under conjugation

- `SimilitudeModel.discreteValuation_c` gives invariance of the normalized discrete valuation
  under `C.unitary.c w : B (bar w) → B w`. The corresponding order identity
  `SimilitudeModel.ord_c` is in `SimilitudeTorusLattice`.
- `matrixUnit_T_apply_ne`, `isDiag_matrixUnit_T`: diagonal similitudes have diagonal matrices
  at every index.
- `diagonalOrd_add_diagonalOrd_bar_rev`: for `t ∈ C.T`,
  `diagonalOrd t w j + diagonalOrd t (bar w) (rev j)` is the order at `w` of the multiplier of
  `t`. This is the `(j, j)` entry of the similitude identity `g · g* = ν(g)`.
  `diagonalOrd_add_diagonalOrd_rev_of_bar_eq` is the case `bar w = w`.
- `antitone_diagonalOrd_bar`: if the diagonal orders of `t` decrease at `w`, they decrease at
  `bar w`.
- `matrixUnit_conj_apply`, `matrixUnit_inv_apply_of_eq_one`, `matrixUnit_inv_apply_of_eq_perm`,
  `matrixUnit_conj_perm_apply`: matrices of conjugates. If `g` is the permutation matrix of `σ`
  at `w`, then at `w` the conjugate `g t g⁻¹` is the diagonal matrix with entries
  `t_{σ j, σ j}`.
- `conj_mem_T`: let `g` be a permutation matrix at `q` and the identity at every index other
  than `q` and `bar q`. Then `g t g⁻¹` is diagonal. `diagonalOrd_conj_perm` and
  `diagonalOrd_conj_of_eq_one` give its diagonal orders: `diagonalOrd t q ∘ σ` at `q`, and
  unchanged at the indices where `g` is the identity.

## Sorted Cartan decomposition

These results assume `[IsTopologicalRing S] [T2Space S] [NeZero n]`.

- `exists_perm_K_at`: for `t ∈ C.T` and an index `q`, there are `g ∈ K` and a permutation `σ`
  such that `g` is the permutation matrix of `σ` at `q`, `diagonalOrd t q ∘ σ` decreases, and `g`
  is the identity away from `q` and `bar q`. If `bar q ≠ q`, `σ` sorts the diagonal orders at
  `q` (`exists_perm_antitone_comp`) and `SimilitudeModel.exists_K_of_split` (module
  `SimilitudeCartan`) extends the permutation matrix to a point of `K`. If `bar q = q`, the
  orders at `q` satisfy the hypothesis of `exists_perm_rev_antitone_comp`. Then `σ` commutes
  with the reversal, so its permutation matrix is an isometry of the antidiagonal form
  (`AntidiagonalCartan.perm_isometry`), and `SimilitudeModel.exists_K_of_fixed` gives the point
  of `K`.
- `exists_conj_sorted_at`: conjugation by such a `g` gives a diagonal similitude whose orders
  decrease at `q` and at `bar q` (`antitone_diagonalOrd_bar`) and are unchanged elsewhere.
- `exists_conj_sorted`: every `t ∈ C.T` is conjugate under `K` to a diagonal similitude whose
  diagonal orders decrease at every index. The proof is by strong induction on a finite set of
  indices that is stable under `bar` and outside of which the orders already decrease. The
  induction starts from the set of all indices, and each step removes some `q` and `bar q` from
  the set.
- `sorted_cartan` (**sorted Cartan decomposition**): every `x ∈ C.G` is `k₁ t k₂` with
  `k₁, k₂ ∈ K` and `t ∈ C.T` whose diagonal orders decrease at every index. It conjugates the
  diagonal representative of `SimilitudeModel.cartan` by `exists_conj_sorted`.

## Triangularity

- `suffixSum_le_of_mul_eq` (**triangularity**): let `t₀, t₁ ∈ C.T`, `u ∈ N` and `k, k' ∈ K`
  with `t₀ u = k t₁ k'`. If the diagonal orders of `t₁` decrease at the index `w`, then for every
  `j ≤ n`

  `suffixSum (diagonalOrd t₁ w) j ≤ suffixSum (diagonalOrd t₀ w) j`.

  At `w` the matrix `X` of `t₀ u` is upper triangular with diagonal `t₀`, and it factors as
  `A · diag(t₁) · B` with integral `A` and `B`, the matrices of `k` and `k'`. Since `t₁` is
  sorted, every sum of `j` distinct orders of `t₁` is at least the sum over the last `j`
  positions (`SatakeAlgebra.suffixSum_le_sum_emb`). By
  `SatakeAlgebra.sum_emb_ge_of_triangular`, applied to the principal minor on the last `j`
  positions (`SatakeAlgebra.lastEmb`), this lower bound passes to the orders of the diagonal
  entries of `X`, which are those of `t₀`.

With `m = t₀` and `m' = t₁` this is the form used here of Cartier's remark on `Km'K ∩ NmK`
(`t₀` normalizes `N`, so `N t₀ K = t₀ N K`). If the intersection is nonempty and `t₁` is
sorted, the suffix sums of `t₁` are bounded by those of `t₀`.
