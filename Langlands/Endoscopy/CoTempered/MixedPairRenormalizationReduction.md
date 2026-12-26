# The change of normalization from `(hat, low)` to `(hat, tgt₀)` on `hat × low`

The module `Langlands.Endoscopy.CoTempered.MixedPairRenormalizationReduction` proves

* `mixedPairRenormalizationReduction : MixedPairRenormalizationReductionStatement`,

that is, the implication stated in `Langlands.Endoscopy.CoTempered.MixedPairFactorRatio`:
`MixedPairFactorRatioStatement` and `MixedNormalizerRatioSignStatement` together imply
`MixedPairRenormalizationStatement` (stated in
`Langlands.Endoscopy.CoTempered.MixedPairInputs`). The two hypotheses are statements of the
module `MixedPairFactorRatio`; this module uses them as hypotheses and does not prove them.

## The mathematics

The source is the proof of Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504, PDF p. 96). The twisted operator acts on `hat × low`, the normalized
parabolic induction to `GL_{n₁+n₂}(E)` of the representation `hat ⊠ low` of the Levi
subgroup `GL_{n₁}(E) × GL_{n₂}(E)` (§3.1, p. 63). The change of normalization replaces
the Rankin–Selberg factor of `(hat, low)` by that of `(hat, tgt₀)` on the same induced space.
On the two-block shape there is a single inversion, so the two normalizations differ by the
ratio of two one-variable normalizing factors. On the line `(z, 0)` for `z` in a punctured
neighbourhood of `0`, the first hypothesis identifies this ratio with the ratio of the
normalizers of `diagonalA (X k)` and `swapRep (X k)`. The target assumes this ratio extends to `0`
with the value `c₀`. So the operator `U` normalized for `(hat, low)` and the operator `U'`
normalized for `(hat, tgt₀)` satisfy `U' = c₀ • U`. The second hypothesis (AGIKMS Lemma 1.7.3)
gives `c₀ = ±1`. In particular `c₀ ≠ 0`, which the target needs because `U'` is a linear
equivalence.

The Lean statement works with rational presentations, not with meromorphic families, so the
proof builds a rational presentation of the operator normalized for `(hat, tgt₀)` out of the
given presentation for `(hat, low)`. The rest of this page describes that construction.

## The implemented proof

Write `w` for the swap of `Fin 2`, `q` for the residue cardinality, `u(s) = q^{-(s₀ - s₁)}`
(`RankinSelberg.spectralPoint`) and `κ = q^{-1}`.

1. **Unpacking.** The hypothesis `IsPairTwistedValue … U` provides a pinned pullback `P`, a
   rational presentation `Pf` of the operator normalized by the pair factors `(L, e)` of the
   reference blocks `thetaBlocks (pairBlocks hat.rep low.rep)`, regular at
   `θ = thetaParameter ![0, 0]`, and the identity
   `U f = induceBlocks … (cast (Pf.value θ (P f)))`.
2. **The factor ratio.** `MixedPairFactorRatioStatement`, applied to `(L, e)`, provides
   pair factors `(L', e')` of `thetaBlocks (pairBlocks hat.rep tgt₀.rep)`. It also gives
   that the function
   `f(z) = N_L(z,0) D_{L',e'}(z,0) / (D_{L,e}(z,0) N_{L'}(z,0))` agrees with the ratio of
   the normalizers on a punctured neighbourhood of `0`. By `ExtendsAtZero … c₀`, after
   shrinking this neighbourhood, `f` agrees there with an analytic function taking value `c₀` at `0`.
   Here `N` and `D` are `normalizingNumerator` and `normalizingDenominator`.
3. **Two-block formulas.** `permutationInversions_swap` shows that the only inversion of `w`
   is `(0, 1)`. Hence (`normalizingNumerator_swap`, `normalizingDenominator_swap`)
   `N_L(s) = L₀₁(κ u(s))` and `D_{L,e}(s) = L₀₁(u(s)) · c · u(s)^m` with `e₀₁ = (c, m)`.
   With `P_A = L₀₁(κX) · L'₀₁(X)` and `P_B = L'₀₁(κX) · L₀₁(X)` this gives
   `f(z) = c' u^{m'} P_A(u) / (c u^m P_B(u))` at `u = q^{-z}`.
4. **Cancelling the pole.** `tendsto_spectralPoint`: `q^{-z}` tends to `1` and avoids `1`
   as `z → 0`, `z ≠ 0`. `pow_rootMultiplicity_dvd_of_tendsto` then shows that
   `(X - 1)^k ∣ P_A`, where `k` is the multiplicity of the root `1` of `P_B`: otherwise
   `f · (u - 1)^{k - j} Q_B(u) = r · Q_A(u)` with `j < k` the multiplicity for `P_A`, and the
   limits give `0 = r₀ Q_A(1) ≠ 0`. Writing `P_B = (X - 1)^k Q_B` with `Q_B(1) ≠ 0` and
   `P_A = (X - 1)^k R` gives `R · P_B = Q_B · P_A`.
5. **The regular functions.** `exists_regular_ratio` takes `a = c' χ(x^{m'}) R(χ(x))` and
   `b = c χ(x^m) Q_B(χ(x))` (`pairRegular`, `x` the pair uniformizer, so that `χ(x)` evaluates
   to `u(s)`). They satisfy `a · (N_{L'} D_{L,e}) = b · (N_L D_{L',e'})` everywhere. On the
   diagonal `s₀ = s₁`, where `u = 1`, `b = c Q_B(1) ≠ 0`. There `a = c₀ b`, because
   `a/b = f` along `(z, 0)` for `z ≠ 0` close to `0`, and limits are unique.
6. **The new presentation.** `isReferenceNormalizedPresentation_scale`: the presentation
   `Pf.scale a b` (numerator `a · num`, denominator `b · den`) presents the operator
   normalized by `(L', e')`. The defining relation is checked with
   `RationalFamily.smul_num_eq_of_isOpen` on the open dense set where `N_L ≠ 0`. There `N_L`
   is cancelled and the relation follows from that of `Pf` and the identity of step 5.
   `value_scale_of_eq`: its value at `θ` is `c₀ • Pf.value θ`, since `b(θ) ≠ 0` and
   `a(θ) = c₀ b(θ)`.
7. **The operator `U'`.** `MixedNormalizerRatioSignStatement` gives `c₀ = 1` or `c₀ = -1`,
   so `c₀ ≠ 0` and `U' = U` followed by `LinearEquiv.smulOfNeZero ℂ _ c₀` is a linear
   equivalence. With the same pinned pullback `P`, the value `c₀ • Pf.value θ` and the same
   transport, linearity of the cast and of `induceBlocks` gives the defining identity of
   `IsPairTwistedValue … U'`. By construction `U' v = c₀ • U v`.

## Declarations

* `MixedPairRenormalization.pow_rootMultiplicity_dvd_of_tendsto`: the divisibility of
  step 4 for complex polynomials and functions with limits along `𝓝[≠] 0`.
* `MixedPairRenormalization.tendsto_spectralPoint`: `q^{-z} → 1` along `𝓝[≠] 0`, within
  `𝓝[≠] 1`, for `q > 1`.
* `MixedPairRenormalization.permutationInversions_swap`,
  `normalizingNumerator_swap`, `normalizingDenominator_swap`: the two-block formulas.
* `MixedPairRenormalization.pairRegular`, `regularEval_pairRegular`: the regular function
  `c χ(x^n) Q(χ(x))` and its value.
* `MixedPairRenormalization.analyticAt_line`: `z ↦ (z, 0)` is analytic.
* `MixedPairRenormalization.exists_regular_ratio`: the regular functions of step 5.
* `MixedPairRenormalization.isReferenceNormalizedPresentation_scale`,
  `MixedPairRenormalization.value_scale_of_eq`: step 6.
* `mixedPairRenormalizationReduction`: the reduction.
