# Block factorization of the constant term of a rotation coset

The module `Langlands.BaseChange.RotationCosetLeviBlocks` evaluates the terms of the
double-coset expansion of the constant term of a parahoric rotation coset. Let `C = α^e` and
`φ = [K : I_C] · 1_{ζ^{d s} I_C}`. The module shows the following. On the support of each term the
modulus character is trivial. The index constant is the product of the block indices. Each term
is therefore a pure tensor over the diagonal blocks of the Levi subgroup. A block term vanishes
unless the jump counts of its block are periodic, and the chain subgroup of periodic jumps in the
standard range is a standard parahoric subgroup. This is the content of condition (4) and
formula (5) in the proof of Waldspurger's lemma IV 3 (i).

## Setting

Let `F` be a nonarchimedean local field with valuation ring `𝒪_F`, uniformizer `ϖ` (`hϖ`) and
normalized absolute value `|·|`. Write `K_n = GL_n(𝒪_F)` (`standardMaximalCompact F n`) and
`ζ = iwahoriRotation hϖ m`, the element of `GL_{m+1}(F)` that normalizes the Iwahori subgroup.
For a block shape `α` of `s` and `e s = m + 1` (`hN`), `C = α^e` is `repeatShape α e (m + 1) hN`
and `I_C = J0 F (blkOf C)` is its standard parahoric subgroup. `C` has `e · t(α)` blocks, where
`t(α) = α.length`.

Let `B` be a block shape of `m + 1` with standard parabolic subgroup `P = L U`. Here
`L = ∏_i GL_{B_i}(F)` is `B.Levi F`, embedded by `B.leviEmbedding F` with image
`B.leviSubgroup F`, and `B.index i a` is the `a`-th coordinate of the `i`-th block. `δ_P^{1/2}`
is `(LocalFieldData.ofInstances F).leviHalfModulus B`. `φ^P` is the normalized constant term
`normalizedParabolicConstantTerm F B φ`. A linear form `D : Distribution (B.Levi F)` is
*invariant under `L ∩ K`* if `D(ψ ∘ Ad(l)⁻¹) = D(ψ)` whenever `l ∈ L ∩ K_{m+1}`.

For jumps `r : Fin n → ℤ` with period `T`, the coordinate lattices are
`Λ_i = {v | i ≤ r_k + T · ord(v_k) for every k with v_k ≠ 0}`. The *chain coset*
`chainCoset hϖ T r k` (module `DiagonalChainCoset`) is the set of `x ∈ GL_n(F)` with
`x Λ_i ⊆ Λ_{i+k}` and `x⁻¹ Λ_{i+k} ⊆ Λ_i` for all `i`. `MatBound hϖ T r k X` states the first
inclusion for a matrix `X`, in terms of its entries. `jumpCount T r i` is the number of
coordinates `p` with `r_p ≡ i (mod T)`. `compositionJumps C` are the jumps of the lattice chain of
`C`. `levelShape r` (module `ChainCosetCompression`) is the block shape whose blocks are the
maximal intervals on which `r` is constant. `MinimalRepresentatives B C` is the Library's set of
permutations `w` that increase on the blocks of `B` and whose inverse increases on the blocks of
`C`. `permutation (m + 1) F w` is the permutation matrix `P_w` sending `e_j` to `e_{w j}`, so
`w̃ = P_w⁻¹` is the permutation matrix of `w⁻¹`. For a subgroup `J`, `General.conjugate J g` is
`g J g⁻¹`, and `H.relIndex G'` is the index `[G' : H ∩ G']`. For functions `g_i` on the blocks,
`SchwartzBruhat.piTensor g` is `ℓ ↦ ∏_i g_i(ℓ_i)`.

## Statement

The module defines `chainSubgroup hϖ T r`, the subgroup of `GL_n(F)` whose carrier is the chain
coset `chainCoset hϖ T r 0`. Along the way it proves that `C(k) C(k') ⊆ C(k' + k)`,
`C(k)⁻¹ = C(-k)` and `1 ∈ C(0)` for `C(k) = chainCoset hϖ T r k` (`mul_mem_chainCoset`,
`inv_mem_chainCoset`, `one_mem_chainCoset`). The matrix form of the first is `matBound_mul`.

`RotationCosetLeviBlocksStatement` (universe `u` of the field) asserts, for every nonarchimedean
local field `F` and uniformizer `ϖ`:

1. (`leviHalfModulus_eq_one_of_mem`) Let `e s = m + 1`, `C = α^e`, `d ∈ ℤ` and `w` a permutation.
   If `ℓ ∈ L` lies in `chainCoset hϖ C.length (compositionJumps C ∘ w) (d · t(α))`, then
   `δ_P(ℓ)^{1/2} = 1`.
2. (`relIndex_conjugate_permutation_eq_prod`) For block shapes `B`, `C` of `m + 1` and every
   permutation `w`,

   `[K_{m+1} ∩ L : L ∩ w̃ I_C w̃⁻¹] = ∏_i [K_{B_i} : K_{B_i} ∩ H_{w,i}]`,

   where `H_{w,i} = chainSubgroup hϖ C.length (a ↦ compositionJumps C (w (B.index i a)))` is the
   chain subgroup of the jumps of `C` pulled back by `w` and restricted to the `i`-th block.
3. (`distribution_constantTerm_eq_sum_piTensor`) Let `e s = m + 1`, `C = α^e`, `d ∈ ℤ`, and
   `φ(x) = [K_{m+1} : I_C]` if `ζ^{-d s} x ∈ I_C` and `0` otherwise. For
   `w ∈ MinimalRepresentatives B C` and each block `i`, let `g_{w,i}` be the function on
   `GL_{B_i}(F)` equal to `[K_{B_i} : K_{B_i} ∩ H_{w,i}]` on the chain coset
   `chainCoset hϖ C.length (a ↦ compositionJumps C (w (B.index i a))) (d · t(α))` and `0`
   elsewhere. Then every linear form `D` invariant under `L ∩ K` satisfies

   `D(φ^P) = ∑_{w ∈ MinimalRepresentatives B C} D(⊗_i g_{w,i})`.
4. (`jumpCount_periodic_of_mem`) Let `T = e τ` with `T > 0`, and let `d` be coprime to `e`. If
   `chainCoset hϖ T r (d τ)` is nonempty, then `jumpCount T r (y + τ) = jumpCount T r y` for all
   `y`. The module also states the contrapositive, `chainCoset_eq_empty_of_not_periodic`.
5. (`chainSubgroup_eq_J0` with `ChainCosetCompression.mem_chainCoset_iff_rotation`) Let
   `r : Fin (m + 1) → ℤ` be antitone with values in `[0, T)`, `T = e τ`, and let the counts
   `jumpCount T r` be `τ`-periodic. Then `chainSubgroup hϖ T r = J0 F (blkOf (levelShape r))`.
   Moreover there is `s` with `e s = m + 1` such that, for every `ν ∈ ℤ`, `x` lies in
   `chainCoset hϖ T r (ν τ)` iff `ζ^{-ν s} x ∈ J0 F (blkOf (levelShape r))`.

In item 3 the functions `φ` and `g_{w,i}` are hypotheses with prescribed values. They are
locally constant with compact support (both are multiples of indicators of compact open sets), so
they exist. The module also proves that a block-diagonal matrix lies in `K_n` exactly when its
blocks do (`leviEmbedding_mem_standardMaximalCompact_iff`) and that the index of item 2 is nonzero
(`relIndex_conjugate_permutation_ne_zero`).

## Proof

*Chain subgroup.* `matBound_mul` composes the inclusions `Y Λ_i ⊆ Λ_{i+d'}` and
`X Λ_{i+d'} ⊆ Λ_{i+d'+d}` (`mapsStep_iff` of `DiagonalChainCoset`). This gives the product rule
for chain cosets. The inverse rule is the symmetry of the definition, and the identity matrix
satisfies the entry bound with shift `0`.

*Item 1.* By `RotationCosetConstantTerm.mem_permutation_rotationCoset_iff`, the hypothesis says
that `ζ^{-d s} P_w ℓ P_w⁻¹ ∈ I_C`. The Library's
`ParabolicConjugateParahoric.ordOf_det_leviProjection_of_mem_rotationCoset` then gives
`e · ord(det ℓ_i) = d · B_i` for every block `i`. The modulus is the product over the pairs of
blocks `i < j` of `|det ℓ_i|^{B_j} / |det ℓ_j|^{B_i}` (`leviModulus_apply`), and
`δ_P^{1/2} = 1` iff `δ_P = 1` (`leviHalfModulus_eq_one`). For each pair, write
`v(x) = v(ϖ)^{ord x}` (`BushnellKutzko.exists_eq_zpow_ordOf_mul`, units having valuation one).
Cancelling
`e > 0` gives `ord(det ℓ_i) · B_j = ord(det ℓ_j) · B_i`. So the valuations of
`(det ℓ_i)^{B_j}` and `(det ℓ_j)^{B_i}` agree. Equal valuations give equal normalized absolute
values (`Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq`, with
`TwistedLocalDescent.normalizedAbs_ofInstances`). So every factor is `1`.

*Item 2.* The Library's `TwistedVanDijk.leviEmbedding_mem_integralGL_iff` says that `K_{m+1}`
meets `L` in `∏_i K_{B_i}`. By `RotationCosetConstantTerm.mem_conjugate_permutation_iff`, `x`
lies in `w̃ I_C w̃⁻¹` iff `x` lies in the chain coset of `compositionJumps C ∘ w` with shift `0`.
By `DiagonalChainCoset.leviEmbedding_mem_chainCoset_iff`, a block-diagonal `ℓ` lies there iff
each `ℓ_i` lies in `H_{w,i}`. So `w̃ I_C w̃⁻¹` meets `L` in `∏_i H_{w,i}`, and
`ParabolicCosetIndex.relIndex_leviSubgroup_eq_prod` gives the product formula.

*Nonvanishing.* `w̃ I_C w̃⁻¹` is the preimage of the open set `I_C`
(`SubfieldOrbitalDescent.isOpen_J0`) under a continuous map, hence open. It therefore has finite
index in the compact group `K_{m+1}` (`ParahoricCosetConstantTerm.finite_quotient`), and its
relative index in the subgroup `K_{m+1} ∩ L` is nonzero.

*Item 3.* Let `c_w = [K_{m+1} ∩ L : L ∩ w̃ I_C w̃⁻¹]`, which is nonzero, and put
`ψ_w = c_w⁻¹ · ⊗_i g_{w,i}`. Item 3 of `RotationCosetConstantTermStatement`
(`distribution_constantTerm_rotationCoset`), with `C = α^e` shift-periodic
(`isShiftPeriodic_repeatShape`), `ν = d` and `t = t(α)`, gives
`D(φ^P) = ∑_w c_w · D(ψ_w)` once its hypothesis on `ψ_w` is checked. That hypothesis is
`ψ_w(ℓ) = δ_P(ℓ)^{1/2}` on the chain coset of `compositionJumps C ∘ w` with shift `d · t(α)` and
`0` off it. If `ℓ` lies in this chain coset, every `ℓ_i` lies in the block chain coset
(`leviEmbedding_mem_chainCoset_iff`). Then `∏_i g_{w,i}(ℓ_i) = ∏_i [K_{B_i} : K_{B_i} ∩ H_{w,i}]`,
which is `c_w` by item 2. Since `δ_P(ℓ)^{1/2} = 1` by item 1, `ψ_w(ℓ) = 1 = δ_P(ℓ)^{1/2}`.
Otherwise some `ℓ_i` lies outside its block chain coset, so `g_{w,i}(ℓ_i) = 0` and `ψ_w(ℓ) = 0`.
Linearity of `D` then turns `c_w · D(ψ_w)` into `D(⊗_i g_{w,i})`.

*Item 4.* By `DiagonalChainCoset.jumpCount_add_eq`, an element of `chainCoset hϖ T r (d τ)`
makes the counts `dτ`-periodic. They are `T`-periodic by definition. So they are periodic under
`gcd(dτ, eτ) = τ` (`ChainCosetCompression.jumpCount_periodic_gcd`), since `d` is coprime to `e`.

*Item 5.* This is `ChainCosetCompression.mem_chainCoset_iff_rotation`. Its case `ν = 0` gives the
equality of the chain subgroup with `J0 F (blkOf (levelShape r))`.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896, IV 3, proof of the lemma, formula (1)
(printed p. 863), conditions (3) and (4) and formula (5) (printed pp. 864–865).

In the proof of IV 3 (i), with `β = α^e` and `L = L(λ)`, Waldspurger studies the function
`f_w(ℓ) = δ(ℓ)^{1/2} ∫_U f^{d,e}_α(w⁻¹ ℓ u w) du` of formula (1). On its support each block `ℓ_j`
satisfies condition (3): `ℓ_j L^{β,j}_i = L^{β,j}_{i+d t(α)}` for all `i`, where `L^{β,j}_i` are
the lattices of `β` cut down to the `j`-th block. Comparing indices, he finds that such `ℓ_j`
exist only if `b_{i,j} = b_{i-d t(α),j}` for all `i`, the index `i` taken modulo `t(β) = e t(α)`.
Since `gcd(d, e) = 1`, this is condition (4), `b_{i,j} = b_{i+t(α),j}`. The `b_{i,j}` count the
coordinates of block `j` at step `i` of the chain. In this module they are the counts
`jumpCount T r` of the restricted jumps `r = (a ↦ compositionJumps C (w (B.index j a)))`, up to the
reindexing `i ↦ t(β) - i`. Item 4 is the necessity of (4), with the same gcd argument. When (4)
holds, he identifies the block condition with `ℓ_j ∈ ζ^{λ_j d/e} I_{(a_j)^e}`, notes that
`δ_P(ℓ) = 1`, and obtains formula (5),

`f_w(ℓ) = mes(U ∩ Ad(w)(I_β)) mes(I_β)^{-1} ∏_j mes(I_{(a_j)^e}) f^{d,e}_{(a_j)}(ℓ_j)`,

together with the identity
`mes[(K ∩ U) K_L w I_β] mes(U ∩ Ad(w)(I_β)) mes(I_β)^{-1} ∏_j mes(I_{(a_j)^e}) = 1`.

Item 1 is the statement `δ_P(ℓ) = 1`. It is proved for every `d` and every permutation, from the
determinant valuations alone. Item 5 is the identification of the block condition with a rotation
coset of the parahoric subgroup of the level shape, with `ζ^{ν s}`, `e s = m + 1`, in the role of
`ζ^{λ_j d/e}`. By item 1 of `RotationCosetConstantTermStatement`, `mes(I)^{-1} = [K : I]` for the
probability Haar measure on `K`. The source's product of the first three measures is the index
`[L ∩ K : L ∩ w̃ I_β w̃⁻¹]`, by `RotationCosetConstantTermStatement`. So the identity becomes
item 2, with `[K_{B_j} : K_{B_j} ∩ H_{w,j}]` in place of `mes(I_{(a_j)^e})^{-1}`. Item 3 combines
(1), (5) and this identity: `g_{w,j}` is `[K_{B_j} : K_{B_j} ∩ H_{w,j}]` times the indicator of the
block chain coset, the analogue of `f^{d,e}_{(a_j)}`. The source's representative `w ∈ W'`
corresponds to the matrix `w̃ = P_w⁻¹` with `w ∈ MinimalRepresentatives B C`, as explained in
`RotationCosetConstantTerm.md`.

In item 3 the sum runs over all of `MinimalRepresentatives B C`. By item 4, for `d` coprime to `e`
the terms whose restricted counts violate (4) have an empty block chain coset, so their
`g_{w,j}` vanish.

The source assumes characteristic zero. The module holds over every nonarchimedean local field.

Not covered by this module:
* the application of item 5 to the blocks of `L`: item 5 is stated on `GL_{m+1}(F)`, and the
  module does not transport it to `GL_{B_j}(F)`, nor check that the restricted jumps are
  antitone with values in `[0, C.length)`;
* the identification of the level shape of the restricted jumps with `(a_j)^e`, and the
  bijection between the `w` satisfying (4) and the tables `M(α, μ)`;
* the final form of IV 3 (i).
