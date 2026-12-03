# The negative auxiliary factor applied to the auxiliary dual vector

The module `RationalWeakExpansionAuxiliaryDualVector` builds the auxiliary dual vector `ǔ`, a
compact-picture section of `Ind_P^G(B^∨)` attached to a compact open subgroup `Q` and a smooth
functional `x̌`. This module computes the image of `ǔ` under the negative factor of the
c-family at the inverse parameter, read on fixed compact pictures (`cFactorOnCompact` of
`RationalWeakExpansionFactorCompact`). The image is `ν(S)` times the lower test section with
value `dualConjugateLinearEquiv … B x̌` on the lower test subgroup. The scalar `ν(S)` is the
measure of the image of `Q ∩ U(ψ₋)` in
`(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`. The proof writes the negative factor as compact translation,
compact standard integral `J_{P̃_s|s·P}` and lower restriction. It composes the reverse
integral `J_{s·P|P_s}` that defines `ǔ` with `J_{P̃_s|s·P}` into `J_{P̃_s|P_s}`, evaluates the
latter on the test vector, and identifies the lower restriction by the uniqueness of test
sections.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1, printed pp. 288–289 (one-based PDF pp. 54–55), defines `c_{P'|P}(s, ω)` using
  `J_{P̃_s|s·P}(sω̌)λ(s)v̌` in the negative tensor factor `Ind_{P̃_s}^G(sĚ)`. The formula
  for `v̌_s` in the proof of V.1.1 on p. 289 gives the half-modulus restriction of this
  section to `M'` used in the lower coefficient on p. 290.
- IV.1 (12), printed p. 283 (one-based PDF p. 49): the composition formula
  `J_{P''|P'} J_{P'|P} = J_{P''|P}` when the three parabolic subgroups have a common Levi
  subgroup and the lengths add.
- V.1.1 (4), printed p. 292 (one-based PDF p. 58), uses evaluation at `1` of
  `J_{P̄'|P'}(π̌')v̌` for a dual section supported in `P'(Ū' ∩ K)` in the nested case.

The statements below are derived lemmas for the proof of V.1.1 (4). The source does not state
them separately.

## Setting

The setting of `RationalWeakExpansionAuxiliaryDualVector`: `G`, `i`, `ν`, `I`, `I'`, `ζ`, `ζ'`,
`n`, `θ_s = n·ζ`, `s·P = P(θ_s)`, `ψ₊ = aux(ζ', θ_s)`, `P_s = P(ψ₊)`, `ψ₋ = aux(-ζ', θ_s)`,
`P̃_s = P(ψ₋)`, the representations `B`, `ⁿB`, `ⁿ(B^∨)`, the parameter transports `par₊`, `par₋`,
the compact open subgroups `K` and `Q`, and the smooth functional `x̌` on `ⁿB`. The hypotheses
`hδ₁`, `h₁`, `hx` define `ǔ = auxiliaryDualVector … x̌ hx`. Write `x̌₋` for
`dualConjugateLinearEquiv … B x̌`, a vector of `ⁿ(B^∨)` retaining the functional on `B`.

- `negativeBaseTestVector` (`T₋`) and `negativeBaseReverseSection` (`N₋`) are the test vector
  and the compact picture of its reverse integral `J_{s·P|P_s}` in base `ψ₋`, from
  `RationalWeakExpansionAuxiliaryDualVector`.
- `hδ₂₀` is the squared-modulus identity of the pair `(P(ψ₊), P(ψ₋))` in base `ψ₋`, and `h₂₀`
  says that `par₋ z⁻¹` lies in the full domain of convergence of the pair integral
  `J_{P̃_s|P_s}` from `P(ψ₊)` to `P(ψ₋)` on `ⁿ(B^∨)` in base `ψ₋`. Write `Y₋` for the compact
  picture at `K` of `J_{P̃_s|P_s} T₋`.
- `ν(S) = pairQuotientMeasure K hK ψ₊ ψ₋ (sourceTestOrbit (radical ψ₊) (radical ψ₋) Q)`, as a
  real number. `sourceTestOrbit` is the image of `Q ∩ U(ψ₋)` in `(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`.
- `IsOuterTestSubgroup i ζ' θ_s Q` (module `RationalWeakExpansionAuxiliaryOuterCell`): `Q` has
  the opposite Iwahori factorization for `ψ₊` (`HasOppositeIwahoriFactorization`), and its
  intersections with the radicals of `ψ₊`, `ψ₋` and their inverses split along the other
  cocharacter (`CommonLeviSplitting.IsCommonLeviSplitting Q ψ₊ ψ₋`).
- `M(ζ')` is the Levi subgroup of `ζ'` in `G(F)`; it is also the Levi subgroup of `-ζ'`.

For the lower restriction (section `Lower`), as in `RationalWeakExpansionLowerTestSection`:
`L = M_{I'}` is the lower ambient group, `χ_s` the lower cocharacter, `eₛ` the lower Levi
conjugation (`lowerLeviConjugation`), and the coefficients of the lower compact picture are the
pullback of `B^∨` along `eₛ⁻¹`, whose coefficient space also contains `x̌₋`. `K'` is a compact open subgroup of `L(F)` with
`L(F) = P(χ_s) K'` (`hK'`, `hPK'`). `ι_G = lowerPointHom … ζ' …` is the map `L(F) → G(F)`
through `M(ζ')`. `Rc₋` is the compact restriction `cFactorCompactRestriction` of the negative
factor (cocharacter `-ζ'`) on `B^∨`. The lower test subgroup of `Q` is
`Q' = lowerTestSubgroup K' ι_G Q`, the points `k ∈ K'` with `ι_G(k) ∈ Q`.

## Statements

- `cFactorCompactTranslation_auxiliaryDualVector`: `Lc₋ B^∨ z⁻¹ ǔ = N₋`, where `Lc₋` is the
  compact translation of the negative factor.
- `compactFamily_negativeBaseReverseSection`: assume that `K` splits along `(ψ₊, θ_s)` and along
  `(θ_s, ψ₋)` (`CommonLeviSplitting.SplitsAlong`), that the squared-modulus identities `hδ₂₁`
  of `(P(θ_s), P(ψ₋))` and `hδ₂₀` hold, and that the three integrals `J_{s·P|P_s}`,
  `J_{P̃_s|s·P}` and `J_{P̃_s|P_s}` (on `ⁿ(B^∨)`, base `ψ₋`) converge at `par₋ z⁻¹`. Then the
  compact form of `J_{P̃_s|s·P}` at `par₋ z⁻¹` maps `N₋` to `Y₋`.
- `negativeImage_eval_of_mem`: if `Q` has the opposite Iwahori factorization for `ψ₊`, then
  `Y₋(k) = ν(S) · x̌₋` for every `k ∈ K ∩ Q`.
- `negativeImage_eval_eq_zero`: if `Q` is an outer test subgroup, then `Y₋(k) = 0` for every
  `k ∈ K ∩ M(ζ')` that is not a product `p q` with `p ∈ P(ψ₊) ∩ M(ζ')` and `q ∈ Q ∩ M(ζ')`.
- `cFactorCompactRestriction_negativeImage`: let `Q` be an outer test subgroup, assume
  `ι_G(K') ⊆ K` (`hKL`) and that every point of `Q ∩ M(ζ')` is `ι_G(k)` for some `k ∈ K'`
  (`hQK'`). Let `t` be a section of the lower compact picture with `t(q) = x̌₋` for `q ∈ Q'`
  (`ht`) and `t(k) = 0` for `k ∈ K'` outside `(P(χ_s) ∩ K') Q'` (`ht0`). Then
  `Rc₋ w Y₋ = ν(S) · t` for every unramified character `w`.
- `cFactorOnCompact_auxiliaryDualVector`: assume the central split torus character statement
  (`hCST`), that `K` splits along `(ψ₊, θ_s)` and `(θ_s, ψ₋)`, that `z⁻¹` lies in the
  convergence region of the negative factor on `B^∨` (`cFactorConvergenceRegion`, `hD`), that
  `h₂₀` holds, and the hypotheses `hQo`, `hKL`, `hQK'`, `ht`, `ht0` of the previous statement.
  Then the negative factor on fixed compact pictures (`cFactorOnCompact` for `-ζ'` on `B^∨`) at
  `z⁻¹` maps `ǔ` to `ν(S) · t`.

## Proofs

`cFactorCompactTranslation_auxiliaryDualVector` holds by the definition of `ǔ` as the inverse
image of `N₋` under the bijection `Lc₋ B^∨ z⁻¹`.

`compactFamily_negativeBaseReverseSection`: `compactFamily_eq_compactEquiv` writes the compact
form of `J_{P̃_s|s·P}` as the compact picture of `pairFamily` applied to the inverse compact
picture. `negativeBase_pairFamily_comp` (module `RationalWeakExpansionFactorBaseChange`, the
composition formula IV.1 (12) for `P_s`, `s·P`, `P̃_s` in base `ψ₋`) gives
`J_{P̃_s|P_s} T₋ = J_{P̃_s|s·P}(J_{s·P|P_s} T₋)`, and the inverse compact picture of `N₋` is
`J_{s·P|P_s} T₋`.

`negativeImage_eval_of_mem`: `compactEquiv_eval` evaluates `Y₋` at `k` as
`(J_{P̃_s|P_s} T₋)(k)`. This equals the value at `1` because the integral of a test vector on
`Q` is right invariant under `Q` (`pairFamily_sourceTestVector_eval_mul`), and the value at `1`
is `ν(S)` times the value of `T₋` at `1` (`pairFamily_sourceTestVector_eval_one`, which uses the
opposite Iwahori factorization).

`negativeImage_eval_eq_zero`: after `compactEquiv_eval`, this is
`pairFamily_auxiliaryTestVector_eval_eq_zero` (module
`RationalWeakExpansionAuxiliaryTestIntegral`) for `α = ζ'` and `β = θ_s`.

`cFactorCompactRestriction_negativeImage`: the restriction of the negative factor uses the map
`ι_G⁻ = lowerPointHom … (-ζ') …` and the Levi subgroup `M(-ζ')`. By
`lowerPointHom_eq_of_centralizer`, `ι_G⁻ = ι_G`, and by `levi_eq_of_centralizer_eq`,
`M(-ζ') = M(ζ')`; this moves the hypotheses `hKL`, `hQK'` and the lower test subgroup from `ζ'`
to `-ζ'`. Both `Rc₋ w Y₋` and `ν(S) · t` are lower compact-picture sections. By
`Langlands.Plancherel.compactPicture_eq_of_test` it suffices that both equal `ν(S) · x̌₋` on `Q'`
and vanish off `(P(χ_s) ∩ K') Q'`. For `ν(S) · t` this is `ht` and `ht0`. For `Rc₋ w Y₋`, the
values on `Q'` come from `cFactorCompactRestriction_eval_lowerTest` and
`negativeImage_eval_of_mem`. The vanishing comes from `cFactorCompactRestriction_eval_eq_zero`
with `P = P(ψ₊)` and `negativeImage_eval_eq_zero`: a lower point `l` with `ι_G(l) ∈ P(ψ₊)` lies
in `P(χ_s)` by `mem_lowerParabolic_of_lowerPointHom_mem` for `ζ'`.

`cFactorOnCompact_auxiliaryDualVector`: `cFactorOnCompact_eq` writes the negative factor at
`z⁻¹` as `Rc₋ z⁻¹ ∘ J_{P̃_s|s·P} ∘ Lc₋ B^∨ z⁻¹`, with the integral at the parameter
`cFactorPairParameter` of `z⁻¹`, whose value is `par₋ z⁻¹`. The squared-modulus identities of
`(P(θ_s), P(ψ₋))` and `(P(ψ₊), P(ψ₋))` come from `squaredModulus_of_centralSplitTorusCharacter`.
Then `cFactorCompactTranslation_auxiliaryDualVector`,
`compactFamily_negativeBaseReverseSection` and `cFactorCompactRestriction_negativeImage` give
the statement.
