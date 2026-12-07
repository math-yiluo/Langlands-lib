# Cosets of coordinate lattice chains described by the entries

The module `Langlands.BaseChange.DiagonalChainCoset` describes, by bounds on the orders of matrix
entries, the set of invertible matrices that shift a chain of coordinate lattices by a fixed
number of steps, and proves the properties of these sets used in the coset bookkeeping of
Waldspurger's proof of his lemma IV 3 (i). Its summary statement is
`Langlands.BaseChange.DiagonalChainCosetStatement`, proved by
`Langlands.BaseChange.diagonalChainCoset`.

## Setting

`F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`), `ϖ` a uniformizer
(`Irreducible ϖ`) and `ordOf hϖ` the normalized order. Fix a period `T : ℕ` and jumps
`r : Fin n → ℤ`. For `i ∈ ℤ` the coordinate lattice is

`Λ_i = {v ∈ Fⁿ | v_p ≠ 0 → i ≤ r_p + T · ord(v_p) for every p}`

(`DiagonalChainCoset.InStep hϖ T r i v` says `v ∈ Λ_i`). For the jumps
`compositionJumps C p = compositionJump C p` of a block shape `C` of `m + 1` and `T = C.length`,
these are the lattices of the Library's `compositionChain hϖ C` (by `mem_compositionChain`), which
is Waldspurger's chain `L^α_i` of I 7 for the composition `α` of `C`.

* `DiagonalChainCoset.MatBound hϖ T r d X`: for all `p, q` with `X p q ≠ 0`,
  `r_q + d ≤ r_p + T · ord(X p q)`.
* `DiagonalChainCoset.chainCoset hϖ T r k`: the `x ∈ GL_n(F)` with `MatBound … k x` and
  `MatBound … (-k) x⁻¹`.
* `DiagonalChainCoset.jumpCount T r i`: the number of coordinates `p` with `T ∣ i - r_p`.

## Statement

`DiagonalChainCosetStatement` (universe `u` of the field) asserts, for every such `F` and `ϖ`:

1. For all `T, r, k`:
   1. (`mapsStep_iff`) a matrix `X` maps every `Λ_i` into `Λ_{i+d}` if and only if
      `MatBound hϖ T r d X`. Hence `chainCoset hϖ T r k` is the set of `x` with `x Λ_i ⊆ Λ_{i+k}`
      and `x⁻¹ Λ_{i+k} ⊆ Λ_i` for all `i`, that is `x Λ_i = Λ_{i+k}`.
   2. (`blockDiagonalClosed_chainCoset`) for every block shape `B` of `n`, the chain coset
      contains `ℓ` whenever it contains `ℓu` with `ℓ` in the standard block Levi subgroup and `u`
      in the unipotent radical (`BlockDiagonalCoset.BlockDiagonalClosed`).
   3. (`leviEmbedding_mem_chainCoset_iff`) a block-diagonal `B.leviEmbedding F ℓ` lies in the
      chain coset of `(r, k)` if and only if each block `ℓ i` lies in the chain coset of
      `(a ↦ r (B.index i a), k)`.
   4. (`permutation_conj_mem_chainCoset_iff`) for a permutation `σ` with permutation matrix
      `P_σ`, `P_σ x P_σ⁻¹ ∈ chainCoset hϖ T r k` if and only if `x ∈ chainCoset hϖ T (r ∘ σ) k`.
   5. (`jumpCount_add_eq`) if `T > 0` and the chain coset of `(r, k)` contains some `x`, then
      `jumpCount T r (i + k) = jumpCount T r i` for every `i`.
2. For every block shape `C` of `m + 1`:
   1. (`mem_J0_iff`) `x ∈ J0 F (blkOf C)` if and only if
      `x ∈ chainCoset hϖ C.length (compositionJumps C) 0`;
   2. (`rotation_inv_mul_mem_J0_iff`) if `IsShiftPeriodic C s t` with `s ≤ m + 1`, then for
      `ν ∈ ℤ` and `ζ = iwahoriRotation hϖ m`, `(ζ^{ν s})⁻¹ x ∈ J0 F (blkOf C)` if and only if
      `x ∈ chainCoset hϖ C.length (compositionJumps C) (ν t)`.

The module also proves the ultrametric order bounds `min_le_ordOf_add`, `le_ordOf_sum` and
`ordOf_prod` and the definitional identity `chainCoset_eq_entrywiseSet` with
`BlockDiagonalCoset.entrywiseSet`.

## Proof

* `mapsStep_iff`. If `X` shifts the lattices, apply it to the basis vector `e_q`, which lies in
  `Λ_{r_q}`: the `p`-th coordinate of `X e_q` is `X p q` and must lie in `Λ_{r_q + d}`.
  Conversely, each coordinate `(Xv)_p = Σ_q X p q v_q` is a sum of terms of order at least
  `(i + d - r_p)/T`, and `le_ordOf_sum` (the ultrametric inequality, from `min_le_ordOf_add`)
  bounds the order of the sum.
* `blockDiagonalClosed_chainCoset`. By `chainCoset_eq_entrywiseSet` the chain coset is the
  entrywise set of `BlockDiagonalCoset` whose entry conditions all hold at `0`, and
  `BlockDiagonalCoset.blockDiagonalClosed_entrywiseSet` applies.
* `leviEmbedding_mem_chainCoset_iff`. The entries of `B.leviEmbedding F ℓ` inside the `i`-th
  diagonal block are those of `ℓ i` and the others vanish; the inverse of a block-diagonal matrix
  is the block-diagonal matrix of the inverses.
* `permutation_conj_mem_chainCoset_iff`. By `permutation_conjugate_entry`, the `(p, q)` entry of
  `P_σ x P_σ⁻¹` is `x (σ⁻¹ p) (σ⁻¹ q)`; reindex the bounds by `σ`.
* `mem_J0_iff` and `rotation_inv_mul_mem_J0_iff`. By `mem_compositionChain`, `InStep` for the
  jumps of `C` is membership in the lattices of `compositionChain hϖ C`, so by `mapsStep_iff`
  `CriticalDerived.Shifts (compositionChain hϖ C) d x` (`x` and `x⁻¹` shift the chain by `d` and
  `-d`) is membership in `chainCoset hϖ C.length (compositionJumps C) d`
  (`shifts_compositionChain_iff`). The Library's `ParahoricRotationCoset.mem_coset_iff_shifts`
  identifies the coset `ζ^{ν s} J0 F (blkOf C)` with the elements shifting the chain by `ν t`;
  for `J0` itself, `CyclicInductionParahoricSupport.shifts_toLin_of_mem_J0` and
  `ParahoricRotationCoset.mem_J0_of_shifts_zero` give the two inclusions.
* `jumpCount_add_eq`. Let `c_p(i) = ⌈(i - r_p)/T⌉`, the least integer `c` with
  `i ≤ r_p + T c` (the private `stepOrd`), and `D_i` the diagonal matrix with entries
  `ϖ^{c_p(i)}`. For `x` in the chain coset of `(r, k)` the entry bounds make
  `Y = D_{i+k}⁻¹ x D_i` and `Y' = D_i⁻¹ x⁻¹ D_{i+k}` integral matrices with `Y Y' = 1`, so their
  determinants are integral (`ParabolicConjugateParahoric.det_mem_integer`) with product `1`, and
  `ord det Y = 0`. Hence `ord det x = Σ_p (c_p(i + k) - c_p(i))` for every `i` (`ordOf_prod` for
  the diagonal determinants). Since `c_p(i + 1) = c_p(i) + 1` if `T ∣ i - r_p` and
  `c_p(i + 1) = c_p(i)` otherwise, subtracting this formula at `i` from the one at `i + 1` gives
  `jumpCount T r (i + k) - jumpCount T r i = 0`.

The summary theorem `diagonalChainCoset` collects these results.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896, I 7 (the lattices `L^α_i`, printed p. 854)
and IV 3, proof of the lemma (printed pp. 863–865).

In the proof of IV 3 (i), Waldspurger describes the coset `ζ^{nd/e} I_β` and the groups `L`, `P`
by their action on a lattice chain (printed p. 864), proves the equivalence of
conditions (i) and (ii) of formula (2), and then, for a fixed diagonal block `j`, states that an
`ℓ_j` mapping the `i`-th lattice of the chain of that block onto the `(i + dt(α))`-th for all `i`
(condition (3)) exists if and only if the index of the `(i + 1)`-th lattice in the `i`-th equals
the index of the `(i + 1 + dt(α))`-th in the `(i + dt(α))`-th for all `i` (printed p. 865), which
leads to condition (4). In the present notation:

* item 1.1 is the description of a coset of the chain by entries that the source uses implicitly
  when it passes between `ζ^{nd/e} I_β` and the lattices;
* items 1.2 and 1.3 are the block projection step of the proof of (i) ⇒ (ii) and the reduction to
  the diagonal blocks before (3); item 1.2 replaces the source's index comparison (as in
  `BlockDiagonalCosetConstantTerm`);
* item 1.4 is the conjugation by the Weyl representative `w` attached to a table `b`;
* item 1.5 is the necessity of the index condition before (4): the exponent of
  `[Λ_i : Λ_{i+1}]` is the number of coordinates with `r_p ≡ i (mod T)`, which is `jumpCount T r i`
  (this identification is not stated in Lean; the theorem is stated with `jumpCount`). The proof
  by determinants replaces the index computation of the source. The sufficiency of the condition
  is not covered;
* items 2.1 and 2.2 identify the cosets `ζ^{ν s} I` of the source with chain cosets of the jumps
  of a block shape.

Not covered by this module: the tables `M(α, μ)` and their Weyl representatives, the compression
of the jumps to the chains of the blocks, the counting of cosets and the indices
`[K_L : L ∩ J_w]`, and the assembly of IV 3 (i).

The source works in characteristic zero; the module holds over every nonarchimedean local field,
and items 1.1–1.5 do not use the Haar measure.
