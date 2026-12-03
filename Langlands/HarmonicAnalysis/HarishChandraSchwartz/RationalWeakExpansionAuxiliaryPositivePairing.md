# The positive auxiliary factor against a lower test section

The module `RationalWeakExpansionAuxiliaryDualVector` builds the auxiliary dual vector `ǔ`, a
compact-picture section of `Ind_P^G(B^∨)` attached to a compact open subgroup `Q` and a smooth
functional `x̌`. The module `RationalWeakExpansionAuxiliaryDualImage` computes the image of `ǔ`
under the negative factor of the c-family. This module treats the positive factor `F₊` of the
c-family, read on fixed compact pictures (`cFactorOnCompact` of
`RationalWeakExpansionFactorCompact`), and puts the pieces together into two pairing
identities on the lower group.

1. `F₊` maps a section `s` that is right invariant under `Q ∩ K` to a lower section that is
   right invariant under the lower test subgroup `Q'`. The value of `F₊ s` at `1` is the value
   at `1` of the compact standard integral `J_{P_s|s·P}` of the compact translation of `s`. So
   the pairing of `F₊ s` with a lower test section is a mass times the value of the test
   functional.
2. The mass `μ_K((P(ψ₊) ∩ K)(Q ∩ K))` of the test support at `K` equals
   `γ⁻¹ · ν(S) · μ_{K'}((P(χ_s) ∩ K') Q')`, where the last factor is the mass of the lower test
   support.
3. For `s` right invariant under `Q ∩ K`, the pairing `⟨s, ǔ⟩_K` equals, up to these masses,
   the pairing at `K'` of `F₊ s` with the transported lower test section `δ t`. The section `t`
   has value `dualConjugateLinearEquiv … B x̌` on `Q'`.
4. The pairing of `F₊ v` with the image of `ǔ` under the negative factor is the pairing of
   `F₊ v` with `δ t`, up to the constant `γ⁻¹` and the masses. The negative image is also
   transported by `δ` before pairing.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1, printed pp. 288–289 (one-based PDF pp. 54–55), defines `c_{P'|P}(s, ω)` using the
  tensor of the sections `J_{P_s|s·P}(sω)λ(s)v` and `J_{P̃_s|s·P}(sω̌)λ(s)v̌` with scalar
  `γ(G|M')⁻¹`. In the proof of V.1.1 the formulas for `v_s` and `v̌_s` on p. 289 give the
  half-modulus restrictions to `M'` used in the lower coefficient on p. 290.
- V.1.1 (4), printed p. 292 (one-based PDF p. 58), computes the pairing with a dual section
  supported in `P'(Ū' ∩ K)` by replacing the integral over `P' \ G` with the integral
  over `Ū' ∩ K` multiplied by `γ(G|M')⁻¹`.

The statements below are derived lemmas for the proof of V.1.1 (4). The source does not state
them separately.

## Setting

The setting of `RationalWeakExpansionAuxiliaryDualVector`: `G`, `i`, `ν`, `I`, `I'`, `ζ`, `ζ'`,
`n`, `θ_s = n·ζ`, `s·P = P(θ_s)`, `ψ₊ = aux(ζ', θ_s)`, `P_s = P(ψ₊)`, `ψ₋ = aux(-ζ', θ_s)`,
`P̃_s = P(ψ₋)`, the representation `B` of the Levi subgroup `M = M_I`, the conjugate `ⁿB`
(`conjugateRep`), the parameter transport `par₊`, the compact open subgroup `K` of `G(F)` with
the Iwasawa decomposition for the minimal parabolic (`hPK`), the open subgroup `Q`, and the
compact translation `Lc₊` (`cFactorCompactTranslation`) of the positive factor. For the
auxiliary dual vector (from the variable block before
`smoothDualPairing_cFactorOnCompact_eval_one`), also `hδ₁`, `h₁`, the compactness `hQ` of `Q`,
the functional `x̌` of `ⁿB` and the hypothesis `hx` that `x̌` is fixed by the relevant
conjugate of `Q`; then `ǔ = auxiliaryDualVector … x̌ hx`.

The lower setting, as in `RationalWeakExpansionLowerTestSection`: `L = M_{I'}` is the lower
ambient group, `χ_s` the lower cocharacter, `eₛ` the lower Levi conjugation
(`lowerLeviConjugation`). `K'` is a compact open subgroup of `L(F)` with `L(F) = P(χ_s) K'`
(`hK'`, `hPK'`). `ι_G = lowerPointHom … ζ' …` is the map `L(F) → G(F)` through the Levi
subgroup `M(ζ')`. `F₊` is `cFactorOnCompact` for `ζ'` on `B`. It needs the central split torus
character statement (`hCST`). Its values are compact-picture sections at `K'` with
coefficients the pullback of `B` along `eₛ⁻¹`. The lower test subgroup of `Q` is
`Q' = lowerTestSubgroup K' ι_G Q`, the points `k ∈ K'` with `ι_G(k) ∈ Q`.

Notation:

- `μ_K` and `μ_{K'}` are the Haar probability measures `CompactInduction.measure` of `K` and
  `K'`. `compactTestSupport P K Q` is the subset `(P ∩ K) Q` of `K`.
- `γ = RationalDynamicSource.gammaReal (ζ') K hK`.
- `ν(S) = pairQuotientMeasure K hK ψ₊ ψ₋ (sourceTestOrbit (radical ψ₊) (radical ψ₋) Q)`, as a
  real number. `sourceTestOrbit` is the image of `Q ∩ U(ψ₋)` in `(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`.
- `E = SmoothRep.equivOfIso (contragredientPullbackIso eₛ⁻¹ B).symm` is the coefficient
  equivalence from the pullback of `B^∨` to the contragredient of the pullback of `B`. It retains
  each underlying functional on `B`. The section equivalence `δ` is
  `compactInductionPictureEquiv` along `E`.
- `dCLE = dualConjugateLinearEquiv … B` transports smooth functionals from the smooth dual of
  the positive conjugate of `B` to the negative conjugate of `B^∨`.
- A *lower test section* `t` is a lower compact-picture section for the pullback of `B^∨`
  with `t(q) = dCLE(x̌)` for `q ∈ Q'` (`ht`) and `t(k) = 0` for `k ∈ K'` outside
  `(P(χ_s) ∩ K') Q'` (`ht0`).

## Statements

- `cFactorOnCompact_eval_mul_lowerTest`: let `n ∈ K` (`hnK`), `ι_G(K') ⊆ K` (`hKL`), and let
  `z` lie in the convergence region of the positive factor (`hD`). If `s(k q) = s(k)` for all
  `k ∈ K` and `q ∈ Q ∩ K`, then `(F₊ s)(k q) = (F₊ s)(k)` for all `k ∈ K'` and `q ∈ Q'`.
- `cFactorOnCompact_eval_one`: assume `hKL` and `hD`, a squared-modulus identity `hδ` of the
  pair `(P(θ_s), P(ψ₊))` and that `par₊ z` lies in the full domain of convergence of the pair
  integral from `P(θ_s)` to `P(ψ₊)` on `ⁿB` (`hz`). Then `(F₊ s)(1) = (J (Lc₊ s))(1)` as
  vectors of `B`, where `J` is the compact form `compactFamily` of that integral at `par₊ z`.
- `compactPictureDualPairing_cFactorOnCompact_lowerTest`: under the hypotheses of the first
  statement, let `t'` be a lower section for the contragredient of the pullback of `B` with
  `t'(q) = x'` for `q ∈ Q'` and `t'(k) = 0` off `(P(χ_s) ∩ K') Q'`. Then
  `⟨F₊ s, t'⟩_{K'} = μ_{K'}((P(χ_s) ∩ K') Q') · x'((F₊ s)(1))`.
- `lowerPointHom_preimage_compactCellSet`: let `Q` be an outer test subgroup
  (`IsOuterTestSubgroup i ζ' θ_s Q`, module `RationalWeakExpansionAuxiliaryOuterCell`), assume
  `hKL` and that every point of `Q ∩ M(ζ')` is `ι_G(k)` for some `k ∈ K'` (`hQK'`). Then the
  points `k ∈ K'` with `ι_G(k) ∈ K ∩ P(ψ₊) Q` (`compactCellSet`) are exactly the points of
  `(P(χ_s) ∩ K') Q'`.
- `compactTestSupport_measure_eq_lower`: let `K` split along `(ψ₊, ψ₋)`
  (`CommonLeviSplitting.SplitsAlong`, `hKs`), let `Q ≤ K` be an outer test subgroup, assume
  `hKL`, `hQK'`, and that every `p ∈ K ∩ P(ζ')` is `ι_G(k) u` with `k ∈ K'` and `u ∈ U(ζ')`
  (`hKP`). Then
  `μ_K((P(ψ₊) ∩ K)(Q ∩ K)) = γ⁻¹ · ν(S) · μ_{K'}((P(χ_s) ∩ K') Q')`.
- `smoothDualPairing_cFactorOnCompact_eval_one`: under the hypotheses of
  `cFactorOnCompact_eval_one`, the functional of the contragredient of the pullback of `B`
  obtained from `dCLE(x̌)` through `contragredientPullbackIso` takes at `(F₊ s)(1)` the value
  `x̌((J (Lc₊ s))(1))`.
- `compactPictureDualPairing_auxiliaryDualVector_lower`: assume `n ∈ K`, `Q ≤ K`, `hKL`,
  `hD`, that `ⁿB` is nontrivial, and the hypotheses `hδ`, `hδ₀`, `hz`, `h₀`, `hA`, `hi₀`,
  `hi₁` of `compactPictureDualPairing_auxiliaryDualVector` (module
  `RationalWeakExpansionAuxiliaryDualVector`). These are the squared-modulus identities and
  convergence of the integrals between `P(θ_s)` and `P(ψ₊)` at `par₊ z` and its inverse,
  admissibility of `ⁿB ⊗ par₊ z`, and irreducibility of its two normalized inductions. Let `t`
  be a lower test section. Then for every section `s` that is right invariant under `Q ∩ K`,
  `μ_{K'}((P(χ_s) ∩ K') Q') · ⟨s, ǔ⟩_K = μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · ⟨F₊ s, δ t⟩_{K'}`.
- `compactPictureDualPairing_negativeFactor_auxiliaryDualVector`: assume that `K` splits along
  `(ψ₊, θ_s)`, `(θ_s, ψ₋)` and `(ψ₊, ψ₋)`, that `Q ≤ K` is an outer test subgroup, `hD`, that
  `z⁻¹` lies in the convergence region of the negative factor on `B^∨` (`hD'`), the convergence
  hypothesis `h₂₀` of the pair integral `J_{P̃_s|P_s}` on `ⁿ(B^∨)` at `par₋ z⁻¹`, and `hKL`,
  `hQK'`, `hKP`. Let `t` be a lower test section and `F₋` the negative factor on fixed compact
  pictures (`cFactorOnCompact` for `-ζ'` on `B^∨`) at `z⁻¹`. Then for every compact-picture
  section `v` of `Ind_P^G(B)`,
  `γ⁻¹ · μ_{K'}((P(χ_s) ∩ K') Q') · ⟨F₊ v, δ (F₋ ǔ)⟩_{K'} =
  μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · ⟨F₊ v, δ t⟩_{K'}`.

## Proofs

`cFactorOnCompact_eval_mul_lowerTest`: `cFactorOnCompact_eq` writes `F₊` as the lower
restriction `Rc₊` of the compact standard integral `J` of the compact translation `Lc₊ s`.
`cFactorCompactTranslation_eval_mul` (module `RationalWeakExpansionAuxiliaryDualVector`) gives
the right invariance of `Lc₊ s` under `Q ∩ K`, and
`ActualCommonLeviV3.compactFamily_eval_mul_of_eval_mul` that of `J (Lc₊ s)`.
`cFactorCompactRestriction_mul_lowerTest` (module `RationalWeakExpansionLowerTestSection`)
carries it to `Q'`.

`cFactorOnCompact_eval_one`: after `cFactorOnCompact_eq`, this is
`cFactorCompactRestriction_eval_of_mem` at `k = 1`, with `ι_G(1) = 1`. The lower restriction
divides by a half-modulus factor that is `1` on `K'`.

`compactPictureDualPairing_cFactorOnCompact_lowerTest` is
`compactPictureDualPairing_eq_of_test` (module `CompactPictureTestPairing`) at `K'` for the
open subgroup `Q'` (`isOpen_lowerTestSubgroup`), with the right invariance of
`cFactorOnCompact_eval_mul_lowerTest`.

`lowerPointHom_preimage_compactCellSet`: let `k ∈ K'` with `ι_G(k) = p q`, `p ∈ P(ψ₊)`,
`q ∈ Q`. Since `ι_G(k) ∈ M(ζ')`, `IsOuterTestSubgroup.levi_mem_mul_iff` (module
`RationalWeakExpansionAuxiliaryTestMass`) allows `p ∈ P(ψ₊) ∩ M(ζ')` and `q ∈ Q ∩ M(ζ')`. By
`hQK'`, `q = ι_G(l)` with `l ∈ K'`, so `l ∈ Q'`. Then `ι_G(k l⁻¹) = p ∈ P(ψ₊)`, so `k l⁻¹`
lies in `P(χ_s)` by `mem_lowerParabolic_of_lowerPointHom_mem`, and `k = (k l⁻¹) l`.
Conversely, for `k = p q` with `p ∈ P(χ_s) ∩ K'` and `q ∈ Q'`,
`lowerPointHom_mem_of_mem_lowerParabolic` gives `ι_G(p) ∈ P(ψ₊)`, `ι_G(q) ∈ Q`, and
`ι_G(k) ∈ K` by `hKL`.

`compactTestSupport_measure_eq_lower`: `compactTestSupport_measure_eq` (module
`RationalWeakExpansionAuxiliaryTestMass`) is applied with `α = ζ'`, `β = θ_s`, the group
`H = K'` and the map `e = ι_G` restricted to `K'`, with `μ' = μ_{K'}`. This map is
measurable because it is continuous (`continuous_lowerPointHom`). It takes values in
`M(ζ') ⊆ P(ζ')` (`lowerPointHom_mem_levi`, `Dynamic.centralizer_le_parabolic`) and in `K`
(`hKL`). The measure `μ_{K'}` is a right invariant probability measure
(`compactInductionMeasure_isMulRightInvariant`, module `CompactFamilyTestDual`). This gives
`γ⁻¹ · ν(S) · μ_{K'}(ι_G⁻¹(K ∩ P(ψ₊) Q))`, and `lowerPointHom_preimage_compactCellSet`
identifies the preimage.

`smoothDualPairing_cFactorOnCompact_eval_one`: `contragredientPullbackIso` and
`dualConjugateLinearEquiv` keep each functional on `B`, so both sides are `x̌` applied to
the two sides of `cFactorOnCompact_eval_one`.

`compactPictureDualPairing_auxiliaryDualVector_lower`: `compactPictureDualPairing_auxiliaryDualVector`
gives `⟨s, ǔ⟩_K = μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · x̌((J (Lc₊ s))(1))`. The section `δ t` has the
value `E(dCLE(x̌))` on `Q'` and vanishes off `(P(χ_s) ∩ K') Q'` by
`compactInductionPictureEquiv_eval`. Thus `compactPictureDualPairing_cFactorOnCompact_lowerTest`
gives `⟨F₊ s, δ t⟩_{K'} = μ_{K'}((P(χ_s) ∩ K') Q') · E(dCLE(x̌))((F₊ s)(1))`, and
`smoothDualPairing_cFactorOnCompact_eval_one` identifies the last factor with
`x̌((J (Lc₊ s))(1))`.

`compactPictureDualPairing_negativeFactor_auxiliaryDualVector`:
`cFactorOnCompact_auxiliaryDualVector` (module `RationalWeakExpansionAuxiliaryDualImage`)
gives `F₋ ǔ = ν(S) · t`. The map `δ` and the pairing are linear in the dual section
(`map_smul`, `compactPictureDualPairing_smul_right`), so the left side is
`γ⁻¹ · μ_{K'}((P(χ_s) ∩ K') Q') · ν(S) · ⟨F₊ v, δ t⟩_{K'}`. By
`compactTestSupport_measure_eq_lower`, this equals the right side.
