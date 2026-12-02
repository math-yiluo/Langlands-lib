# The integer-shift case of the centralizer Moy–Prasad isomorphism over `F^ur`

This module belongs to the Library's Kaletha–Prasad Bruhat–Tits development
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, cited as KP). It
proves `MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement` of the
module `KPMinimalCongruentCentralizerUnramifiedCases`. That statement is
part (1) of KP Theorem 13.5.1 under condition (2) of KP §13.5, for the
centralizer `Z` of the maximal split torus, over `K = F^ur` and with Galois
equivariance. The proof follows
KP's proof of Theorem 13.5.1 under condition (2) (printed p. 475), carried out
over the integers `𝒪_K` of `K`.

## Result

- `minimalCongruentCentralizerUnramifiedIntegerShiftCase :
  MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement`. Let
  `r = r₀ + n` with `0 ≤ r₀ < 1` and `n` a positive integer, and let
  `r ≤ s ≤ r₀ + 2n`. Then `MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s`
  holds: there is a surjective homomorphism
  `Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with kernel `Z(K)_{x₀,s}`, and it
  commutes with every `σ ∈ Aut(K/F)`. The proof does not use `r₀ < 1`.

Every other declaration of the module is private.

## Notation

`F` is a nonarchimedean local field and `K = inertiaFixedField F`. The integers
of `K` are `𝒪_K = fixedFieldIntegers F`. `Z = P.centralizer.Z` and
`Z_K = baseChanged F K Z`. `𝒵_t = P.centralizerModel hZ t` is the smooth model
of `Z` over `𝒪_F` at depth `t`, and `Q_t` is its base change
`𝒵_t.baseChange 𝒪_K K` to `𝒪_K`. For a smooth model `Q` over `𝒪_K` and
`k ≥ 1`, `Q.congruenceSubgroupAt k` is the level-`k` congruence subgroup of
`Q(𝒪_K)`, and `Q.lieLatticeAt k` is the lattice `𝔪^k · Lie(Q)`. In the proof,
`k` is the integer `n` of the statement.

## Proof

**Groups and lattices of the base-changed models.** For every depth `t` and
every `k ≥ 1`:

- `Q_t(𝒪_K) = Z(K)_{x₀,t}`. This is the Library theorem
  `ParahoricBuildingData.centralizerModel_unramifiedIntegralPoints`.
  `Q_t` is smooth by `IntegralModel.isSmooth_baseChange`.
- `Q_t.congruenceSubgroupAt k = Z(K)_{x₀,t+k}`
  (`unramifiedModel_congruenceSubgroupAt`). This follows from
  `unramifiedMoyPrasadCongruence`, applied to the quasi-split group `Z_K`
  with the building datum `P.centralizerUnramifiedApartmentLift.2.buildingData`
  at `x₀`, and to the model `Q_t`.
- `Q_t.lieLatticeAt k = Lie(Q_{t+k})`
  (`unramifiedModel_lieLatticeAt`), so its additive subgroup is
  `𝔷(K)_{t+k}`. By KP Lemma A.5.13(4) (`IntegralModel.congruenceModelLieLattice`),
  `Q_t.lieLatticeAt k` is the Lie lattice of the level-`k` congruence model
  (dilatation) of `Q_t`. That model is smooth
  (`IntegralModel.dilatationStructure`), and its integral points are the
  level-`k` congruence subgroup `Z(K)_{x₀,t+k} = Q_{t+k}(𝒪_K)`.
  Two smooth models over `𝒪_K` with the same integral points have the same
  Lie lattice. The reason is KP Corollary 2.10.10 over `𝒪_K`
  (`exists_hom_of_map_integralPoints_le` with
  `IntegralModel.smoothHomExtension`): it extends the identity of `Z_K` to a
  model morphism, and `Hom.lieLattice_le_of_id` then compares the lattices.
- These groups and lattices decrease as the depth grows. The groups decrease
  by `minimalCongruentMoyPrasad_antitone`, and the lattices then by the same
  Corollary 2.10.10 argument.

**The homomorphism.** Put `N = Q_{r₀}` and `M = Q_{s-n}`. By the above,
`N.congruenceSubgroupAt n = Z(K)_{x₀,r}` and
`M.congruenceSubgroupAt n = Z(K)_{x₀,s}`. On the Lie side,
`N.lieLatticeAt n = 𝔷(K)_r` and `M.lieLatticeAt n = 𝔷(K)_s`. Since
`s ≤ r₀ + 2n`, we have `N.lieLatticeAt (2n) = 𝔷(K)_{r₀+2n} ⊆ 𝔷(K)_s`.
So the Library's `truncatedCongruenceLieHom` is defined for `N`, `M` and the
levels `n ≤ 2n`. It is the homomorphism of KP Proposition A.5.19
(`congruenceLieHom`) from `N.congruenceSubgroupAt n` to
`N.lieLatticeAt n / N.lieLatticeAt (2n)`, followed by the projection to
`N.lieLatticeAt n / M.lieLatticeAt n`.

- It is surjective by `truncatedCongruenceLieSurjectivity`. Here `𝒪_K` is
  Henselian (`fixedFieldIntegers_strictHenselian`).
- Its kernel is `M.congruenceSubgroupAt n`, by the kernel part of
  `truncatedCongruenceLieProperties`. That result needs a model morphism
  `M → N` extending the identity, which exists by Corollary 2.10.10 because
  `Z(K)_{x₀,s-n} ⊆ Z(K)_{x₀,r₀}`. It also needs
  `N.congruenceSubgroupAt (2n) ⊆ M.congruenceSubgroupAt n`.

This is KP's argument: Proposition A.5.19 applied to `𝒵_{r₀}` at the levels
`n ≤ 2n` gives the isomorphism for `(r₀ + n, r₀ + 2n)`, and the morphism
`𝒵_{s-n} → 𝒵_{r₀}` passes to `(r, s)`.

**Galois equivariance.** The element `σ ∈ Aut(K/F)` acts on `𝒪_K` by
`fixedFieldIntegerAlgAut F σ`. Its compatibility with `σ` on `K` is
`Descent.FiniteUnramified.fixedFieldIntegerAut_coe`.

- The integral points and the Lie lattice of a base change `𝒵.baseChange 𝒪_K K`
  are `σ`-stable: conjugating the coefficients of an integral section, or of
  a Lie element, conjugates its value (`coefficientConjugateSection`,
  `integralPointMap_coefficientConjugateSection`, `coefficientConjugateLie`,
  `lieMap_coefficientConjugateLie`). Hence `Z(K)_{x₀,t}` and `𝔷(K)_t` are
  `σ`-stable.
- `𝔪^n` is generated by `ϖ^n` for a uniformizer `ϖ` of `F`, and `σ` fixes
  `ϖ^n` (`UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer`).
- Let `g ∈ Z(K)_{x₀,r}`, and let `w` be the element of the level-`n` kernel
  of `N` that represents `g`. The element representing `σ(g)` is the
  coefficient conjugate of `w`. Then
  `congruenceLieHom_coefficientConjugate_representatives` gives
  representatives `Y` of the A.5.19 value of `g` and `Y' = σ(Y)` of the
  A.5.19 value of `σ(g)`.
- Suppose the value of `g` is the class of `X`. Then
  `Y - X ∈ M.lieLatticeAt n = 𝔷(K)_s`. Since `σ` acts additively on
  `Lie(Z_K)` and `𝔷(K)_s` is `σ`-stable, `σ(Y) - σ(X) ∈ M.lieLatticeAt n`.
  So the value of `σ(g)` is the class of `σ(X)`.

**Transport to the statement.** `exists_quotientHom_of_eq` transports a
surjective homomorphism with given kernel and equivariance along equalities
of the subgroups and lattices involved. On the way it replaces the quotient
of `𝒪_K`-submodules by the quotient of additive subgroups used in
`MinimalCongruentCentralizerUnramifiedIsomorphismAt`.
`integerShift_exists_quotientHom` assembles the steps for arbitrary models
`M`, `N` of `Z` over `𝒪_F`, and the main theorem applies it to
`𝒵_{r₀}` and `𝒵_{s-n}`.

## Implementation notes

- The models over `𝒪_K` are written `𝒵.baseChange (fixedFieldIntegers F) K`
  with the global algebra instance of `𝒪_K` over `𝒪_F`. With this instance,
  the statements match those about `fixedFieldIntegerAlgAut F σ` and
  coefficient conjugation. `unramifiedCentralizerLie` and
  `centralizerModel_unramifiedIntegralPoints` are stated with
  `baseChangeUnramified`, whose algebra instance unfolds to the same one in
  a single step. So these declarations apply to the models of this module
  without rewriting: `unramifiedModel_integralPoints` is
  `centralizerModel_unramifiedIntegralPoints` itself, and
  `unramifiedModel_lieLatticeAt_of_add_eq` identifies the lattice of
  `Q_{t+k}` with `𝔷(K)_{t+k}` by unfolding.
- The module makes `IntegralModel.instIsAffineHomHomSchemeXOverSpecOfBaseChanged_1`
  a local instance. This is the affineness instance for the generic fibre of
  a base change that the module `CongruenceLieCoefficientConjugation` uses.
  The module also adds two local instances: the Henselian property of `𝒪_K`,
  and the scalar tower `𝒪_F → 𝒪_K → K`.
- The homomorphism is spelled through the local notation `integerShiftHom`,
  declared with `hygiene false`.
- In the equivariance proof, equations in `Lie(Z_K)` involving the Galois
  action are combined with `congrArg` and `Eq.trans` rather than by rewriting.
  Rewriting there makes Lean unfold the Galois action.
- The module sets `backward.isDefEq.respectTransparency` and its `types`
  variant to `false`. Several lemmas raise `maxHeartbeats` to 400000 or
  `maxRecDepth` to 2000, and `baseChangeGaloisLie_sub` raises
  `synthInstance.maxHeartbeats` to 120000. The main theorem raises
  `maxHeartbeats` to 400000; it fails at the default budget.
