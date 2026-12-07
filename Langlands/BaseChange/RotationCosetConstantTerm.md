# Constant terms of parahoric rotation cosets as sums over double cosets

The module `Langlands.BaseChange.RotationCosetConstantTerm` computes the normalized constant term
of the indicator of a coset `zJ` of an open subgroup `J ≤ GL_n(𝒪_E)`, as seen by distributions
on the Levi subgroup that are invariant under conjugation by `L ∩ K`. The result is a sum over
the double cosets `P \ PK / J` of truncated indicators on the Levi, each weighted by the index
`[L ∩ K : L ∩ rJr⁻¹]`. For a standard parahoric subgroup and a power of the Iwahori rotation, the
truncated indicators are coordinate chain cosets. This combines formula (1) and the constants
of formula (5) in the proof of Waldspurger's lemma IV 3 (i).

## Setting

Let `E` be a nonarchimedean local field with valuation ring `𝒪_E`. Let `K = GL_n(𝒪_E)`
(`standardMaximalCompact E n`) carry its Haar probability measure (`standardCompactHaar`). Let
`B` be a block shape with standard parabolic subgroup `P = L U` (`B.parabolic E`, Levi
`B.Levi E = ∏_i GL_{B_i}(E)` embedded by `B.leviEmbedding E`, unipotent radical
`B.unipotentRadical E`). The Haar measure on `U` gives `U ∩ K` volume one
(`standardRadicalHaar`), and `δ_P^{1/2}` is the half modulus
`(LocalFieldData.ofInstances E).leviHalfModulus B`. The normalized constant term
`normalizedParabolicConstantTerm E B φ` is the Library's `φ^P`, given by
`ℓ ↦ δ_P(ℓ)^{1/2} ∫_K ∫_U φ(k⁻¹ ℓ u k) du dk`.

A *linear form invariant under `L ∩ K`* is a `D : Distribution (B.Levi E)` with
`D(ψ ∘ Ad(l)⁻¹) = D(ψ)` whenever `l ∈ L ∩ K`. In Lean this is
`D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ`. For subgroups,
`(General.conjugate J r)` is `rJr⁻¹`, and `H.relIndex G'` is the index `[G' : H ∩ G']`.
`BlockDiagonalClosed B S` says that `ℓu ∈ S` with `ℓ ∈ L`, `u ∈ U` implies `ℓ ∈ S`.

For the parahoric case, let `ϖ` be a uniformizer and `ζ = iwahoriRotation hϖ m` the element of
`GL_{m+1}(E)` that normalizes the Iwahori subgroup. Let `C` be a block shape of `m + 1` with
parahoric subgroup `I_C = J0 E (blkOf C)`. `IsShiftPeriodic C s t` (Library,
`CompositionParahoric`) says that moving a coordinate `s` places to the right raises its block
index by `t`, modulo the number of blocks. `chainCoset hϖ T r k` is the set of `x ∈ GL_n(E)`
that map each coordinate lattice `Λ_i(r)` onto `Λ_{i+k}(r)`, where `T` is the period and
`r : Fin n → ℤ` the jumps. `compositionJumps C` are the jumps of the lattice chain of `C`.
`MinimalRepresentatives B C` is the Library's set of permutations `w` that increase on the
blocks of `B` and whose inverse increases on the blocks of `C`. `permutation (m + 1) E w` is the
permutation matrix `P_w` sending `e_j` to `e_{w j}`.

## Statement

`RotationCosetConstantTermStatement` (universe `u` of the field) asserts, for every
nonarchimedean local field `E`:

1. (`standardCompactHaar_real_mul_index`) for every open subgroup `J` of `GL_n(E)`,
   `mes(J ∩ K) · [K : J ∩ K] = 1`.
2. (`distribution_constantTerm_eq_sum_relIndex`) Suppose the following:
   * `J ≤ K` is open, and `z ∈ GL_n(E)` satisfies `z⁻¹ j⁻¹ x j ∈ J ↔ z⁻¹ x ∈ J` for all
     `j ∈ J`, `x`;
   * `φ(x) = [K : J]` if `z⁻¹ x ∈ J`, and `0` otherwise;
   * `r_i ∈ K`, for `i` in a finite type, satisfy: every `k ∈ K` lies in some `P r_i J`, and
     `r_{i'} ∈ P r_i J` implies `i = i'`;
   * every `r_i J r_i⁻¹` and every `{x | z⁻¹ r_i⁻¹ x r_i ∈ J}` is closed under block-diagonal
     parts;
   * `ψ_i(ℓ) = δ_P(ℓ)^{1/2}` if `z⁻¹ r_i⁻¹ ℓ r_i ∈ J`, and `0` otherwise.

   Then every linear form `D` invariant under `L ∩ K` satisfies

   `D(φ^P) = ∑_i [L ∩ K : L ∩ r_i J r_i⁻¹] · D(ψ_i)`.
3. (`distribution_constantTerm_rotationCoset`) Let `C` be a block shape of `m + 1` with
   `IsShiftPeriodic C s t` and `s ≤ m + 1`, let `ν ∈ ℤ`, and let `φ(x) = [K : I_C]` if
   `ζ^{-ν s} x ∈ I_C` and `0` otherwise. For `w ∈ MinimalRepresentatives B C`, let
   `ψ_w(ℓ) = δ_P(ℓ)^{1/2}` if `ℓ` lies in `chainCoset hϖ C.length (compositionJumps C ∘ w) (ν t)`,
   and `0` otherwise. Then every linear form `D` invariant under `L ∩ K` satisfies

   `D(φ^P) = ∑_w [L ∩ K : L ∩ P_w⁻¹ I_C P_w] · D(ψ_w)`.

The functions `ψ_i` and `ψ_w` are hypotheses with prescribed values. Up to a positive constant
they are the un-averaged constant terms `radicalConstantTerm` of the conjugates of `φ`, so they
exist.

## Proof

*Item 1.* The averaging formula `integral_conj_eq_sum` of `ParahoricCosetConstantTerm` is
applied to the constant function `1`. It gives `1 = ∫_K 1 = mes(J ∩ K) · #(K / J ∩ K)`, and the
number of cosets is the index.

*Item 2.* Choose for every coset `qJ ⊆ K` an index `i(q)` and a factorization
`q = p r_{i(q)} j` with `p ∈ P`, `j ∈ J`. Then `p ∈ K ∩ P`. Its block-diagonal part `ℓ` lies in
`K`, because `K` is closed under block-diagonal parts (`blockDiagonalClosed_standardMaximalCompact`),
so `p = ℓ v` with `ℓ ∈ L ∩ K` and `v ∈ U ∩ K`. The hypothesis on `z` makes `φ` invariant under
conjugation by `J`. Formula (1) for invariant distributions,
`distribution_normalizedParabolicConstantTerm_eq_sum`, then gives

`D(φ^P) = mes(J) ∑_{q ∈ K/J} D(c(r_{i(q)}))`, `c(r) = radicalConstantTerm(x ↦ φ(r⁻¹ x r))`.

The function `x ↦ φ(r_i⁻¹ x r_i)` is `[K : J]` times the indicator of
`{x | z⁻¹ r_i⁻¹ x r_i ∈ J}`. This set is closed under block-diagonal parts, so
`radicalConstantTerm_indicator` of `BlockDiagonalCosetConstantTerm` gives
`c(r_i) = [K : J] · mes{u ∈ U | r_i⁻¹ u r_i ∈ J} · ψ_i`. By item 1, `mes(J)[K : J] = 1`, so

`D(φ^P) = ∑_q mes{u | r_{i(q)}⁻¹ u r_{i(q)} ∈ J} · D(ψ_{i(q)})`.

Grouping the cosets by `i(q)` (`Finset.sum_fiberwise`), the cosets with `i(q) = i` are exactly
those with representative in `P r_i J`, by the disjointness hypothesis. Item 5 of
`ParabolicCosetIndexStatement` (`ncard_mul_standardRadicalHaar_real`) says that their number
times `mes{u | r_i⁻¹ u r_i ∈ J}` is `[L ∩ K : L ∩ r_i J r_i⁻¹]`.

*Item 3.* Item 2 is applied with `J = I_C`, which is open (`isOpen_J0`) and contained in `K`,
with `z = ζ^{ν s}` and with `r_w = P_w⁻¹`.
* The hypothesis on `z` is `ParahoricRotationCoset.conj_mem_coset_iff`.
* The integral lift of the inverse residue permutation matrix of `w` is `P_w⁻¹`
  (`lift_permutation_inv`).
* The Library's `parabolicParahoricRepresentative_bijective` says that these lifts represent
  each double coset `P \ GL_{m+1}(E) / I_C` exactly once. This gives covering and disjointness.
* `x ∈ P_w⁻¹ I_C P_w` iff `P_w x P_w⁻¹ ∈ I_C`. This holds iff `x` lies in the chain coset with
  jumps `compositionJumps C ∘ w` and shift `0` (`mem_J0_iff`, `permutation_conj_mem_chainCoset_iff`
  of `DiagonalChainCoset`). The same holds for `ζ^{-ν s} P_w x P_w⁻¹ ∈ I_C` with shift `ν t`
  (`rotation_inv_mul_mem_J0_iff`).
* Chain cosets are closed under block-diagonal parts (`blockDiagonalClosed_chainCoset`). The
  last bullet therefore gives both closure hypotheses and identifies the condition defining
  `ψ_w`.

The two sums differ only in the `Fintype` instance on `MinimalRepresentatives B C`, which
`convert` reconciles.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896, IV 1 (the functions `f^{d,e}_α`, printed
p. 862) and IV 3, proof of the lemma, formulas (1) and (5) (printed pp. 863–865).

In IV 1 `f^{d,e}_α` is the characteristic function of `ζ^{nd/e} I_{α^e}` divided by
`mes(I_{α^e})`, with `mes(K) = 1`. This is the function `φ` of item 3 with `C = α^e`, `s = n/e`,
`ν = d`, since `mes(I_C)^{-1} = [K : I_C]` by item 1, and `α^e` is shift-periodic with
`t = t(α)` (Library `isShiftPeriodic_repeatShape`).

In the proof of IV 3 (i) Waldspurger uses the disjoint union `K = ⋃_{w ∈ W'} (K ∩ U) K_L w I_β`,
`β = α^e`, with `W'` the elements of minimal length in their class `W_L w W_{L(β)}`. He writes
`(f^{d,e}_α)^P` as `∑_{w ∈ W'} mes[(K ∩ U) K_L w I_β] ∫_{K_L} Ad(k) f_w dk`, where
`f_w(ℓ) = δ(ℓ)^{1/2} ∫_U f^{d,e}_α(w⁻¹ ℓ u w) du` (formula (1), printed p. 863). So `f_w` is
supported where `w⁻¹ ℓ u w ∈ ζ^{sd} I_β`, that is, `ℓu ∈ Ad(w)(ζ^{sd} I_β)` with
`Ad(w)x = w x w⁻¹`. After the lattice computation, for the `w` that survive, he finds that
`δ(ℓ) = 1` on the support. He then obtains formula (5),
`f_w(ℓ) = mes(U ∩ Ad(w)(I_β)) mes(I_β)^{-1} ∏_j mes(I_{(a_j)^e}) f^{d,e}_{(a_j)}(ℓ_j)`, and the
identity `mes[(K ∩ U) K_L w I_β] mes(U ∩ Ad(w)(I_β)) mes(I_β)^{-1} ∏_j mes(I_{(a_j)^e}) = 1`.
Since `∫_{K_L} Ad(k) f_w dk ~_{K_L} f_w`, (1) and (5) give (i) (printed p. 865).

Item 2 is this computation for an arbitrary open `J ≤ K` and an arbitrary admissible `z`, stated
for linear forms invariant under `L ∩ K` (the source's `~_{K_L}`). The source's
`mes[(K ∩ U) K_L w I_β] · mes(U ∩ Ad(w)(I_β)) · mes(I_β)^{-1}` becomes the index
`[L ∩ K : L ∩ wJw⁻¹]`. The source's `Ad(w)` means `x ↦ w x w⁻¹`. Its representative `w` is
`r_w = P_w⁻¹` in item 3, with `w ∈ MinimalRepresentatives B C`, `B = λ`, `C = β`. That `w`
increases on the blocks of `λ` and its inverse on the blocks of `β`, so `w⁻¹` is minimal in
`W_λ w⁻¹ W_β`. The source's representatives in `W'` are minimal in `W_L w W_{L(β)}` in the same
way. Item 3 describes `L ∩ Ad(r_w)(ζ^{ν s} I_C)` as the chain coset with jumps
`compositionJumps C ∘ w`, the lattices `L^β_i` restricted along the representative. It keeps
`δ_P^{1/2}` in `ψ_w`.

The source assumes characteristic zero. The module holds over every nonarchimedean local field.

Not covered by this module:
* the evaluation `δ = 1` on the support;
* the block-by-block identification of the chain cosets with `ζ^{λ_j d/e} I_{(a_j)^e}` and the
  vanishing of the terms that violate condition (4), which use `DiagonalChainCoset` and
  `ChainCosetCompression`;
* the bijection with the tables `M(α, μ)`;
* the final form of IV 3 (i).
