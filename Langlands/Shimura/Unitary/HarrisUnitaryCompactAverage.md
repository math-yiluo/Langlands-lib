# Averaging smooth functions on the norm-one quotient over the compact subgroup

Module `Langlands.Shimura.Unitary.HarrisUnitaryCompactAverage` (namespace `Langlands.Shimura`)
averages smooth functions on the quotient `Q = Δ \ G¹` over right translation by the compact
subgroup `K`, against continuous weights on `K`. For weights whose left translates span a
finite-dimensional space the averages are compact-finite smooth functions. In a
square-integrable realization their classes approximate the class of the function. These are
the ingredients of the density of the compact-finite constituent, proved in
`HarrisUnitaryConstituentDensityProof`.

## Setting and notation

- `G¹ = HarrisUnitaryGroup n I d`, the norm-one group, a closed subgroup of the units of
  `M = I → Matrix (Fin n) (Fin n) ℂ`, and `K = harrisUnitaryCompact n I d`, its compact
  subgroup;
- `Δ` a subgroup of `G¹`, `Q = LeftQuotient Δ`, `q : G¹ → Q` the quotient map, and
  `rightTranslate Δ g` the right translation `Δ x ↦ Δ x g` of `Q`;
- `S∞ = harrisUnitarySmoothQuotient n I d Δ` (smooth functions on `Q`, i.e. functions whose
  pullback along `q` is smooth) and `R∞ = harrisUnitarySmoothCompactAction n I d Δ` (right
  translation by `K` on `S∞`);
- `ν` a finite measure on `K` (Borel σ-algebra), and `L : HarrisUnitaryQuotientL2 n I d Δ` a
  square-integrable realization, with right regular representation `L.rightAction` and class
  map `L.smoothEmbedding : S∞ → Lp ℂ 2 L.measure`.

## Dense finite weights

`Langlands.CompactRepresentativeWeights.finiteWeights` is the star subalgebra of `C(K, ℂ)` of
the functions whose translates under the left regular representation
(`leftRegular h a = (k ↦ a(h⁻¹ k))`) span a finite-dimensional space.

- `harrisUnitaryMatrixCoordinates`: the linear isomorphism of `M` with
  `I × Fin n × Fin n → ℂ` given by the matrix entries.
- `harrisUnitaryCompactMatrixRep`: `K` acts on these coordinates by left multiplication,
  `k · m = k m` in `M`. The action is continuous (`continuous_harrisUnitaryCompactMatrixRep`).
  It is injective (`harrisUnitaryCompactMatrixRep_injective`), because `k` is recovered as
  `k · 1`.
- `dense_harrisUnitaryCompact_finiteWeights`: the finite weights are uniformly dense in
  `C(K, ℂ)`. This is `dense_finiteWeights` (Stone–Weierstrass applied to the matrix
  coefficients of a faithful finite-dimensional representation) for the representation above.

## Compact averages

`harrisUnitaryCompactAverage Δ ν a F` is the function
`z ↦ ∫ a(k) F(z k) dν(k)` on `Q`, where `z k = rightTranslate Δ k z`; on representatives,
`F_a(Δ x) = ∫ a(k) F(Δ x k) dν(k)` (`harrisUnitaryCompactAverage_mk`).

- `harrisUnitaryCompactAverage_mem`: if `F ∈ S∞` and `a` is continuous, then `F_a ∈ S∞`. In the
  exponential chart at `x`, the pullback of `F_a` is `Y ↦ ∫ a(k) F(Δ exp(Y) x k) dν(k)`. The
  kernel `(Y, y) ↦ F(Δ exp(Y) x y)` is smooth on `𝔤₀ × G¹`, so the parametric integral is
  smooth by differentiation under the integral sign over the compact manifold `K`
  (`Langlands.Analysis.compactManifoldIntegrableWeight`, applied to the inclusion `K → G¹`).
- `continuous_harrisUnitarySmooth_compactOrbit`, `integrable_harrisUnitarySmooth_compactOrbit`:
  for `F ∈ S∞` the orbit `k ↦ F(z k)` is continuous, so `k ↦ a(k) F(z k)` is integrable.
- `harrisUnitarySmoothCompactAverage Δ ν F : C(K, ℂ) →ₗ[ℂ] S∞` is `a ↦ F_a`, which is linear in
  the weight (`harrisUnitarySmoothCompactAverage_val` gives its values).
- `harrisUnitarySmoothCompactAverage_leftRegular`: for left-invariant `ν`,
  `R∞ h (F_a) = F_{leftRegular h a}`, by the substitution `k ↦ h k` in the integral
  (`integral_mul_left_eq_self`). Thus `harrisUnitarySmoothCompactAverageIntertwiner` is an
  intertwining map from `leftRegular` to `R∞`.
- `isFiniteVector_harrisUnitarySmoothCompactAverage`: for left-invariant `ν` and a finite
  weight `a`, `F_a` is compact-finite (`FiniteVectors.IsFiniteVector R∞ F_a`): intertwining maps
  send finite vectors to finite vectors.

## Compact averages in a square-integrable realization

Here `Δ` is discrete and `Q` is compact.

- `continuous_harrisUnitaryCompact_rightTranslate`: `(z, k) ↦ z k` is jointly continuous on
  `Q × K` (continuity of the right action of `G¹` on the quotient).
- `ae_ae_harrisUnitaryCompact_rightTranslate_eq`: if measurable `f, g` agree
  `L.measure`-almost everywhere, then for almost every `z`, `f(z k) = g(z k)` for `ν`-almost
  every `k`. The set of `(z, k)` with `f(z k) ≠ g(z k)` is measurable. Its slice at each `k` is
  the preimage of a null set under the measure-preserving map `z ↦ z k`
  (`harrisUnitaryQuotientL2_measurePreserving`), so the set is null for the product measure
  (`Measure.prod_apply_symm`), and `Measure.ae_ae_of_ae_prod` applies.
- `smoothEmbedding_harrisUnitarySmoothCompactAverage`: the class of `F_a` is the Bochner
  integral of the orbit of the class of `F`,

  `L.smoothEmbedding (F_a) = ∫ a(k) • L.rightAction k (L.smoothEmbedding F) dν(k)`.

  By `Langlands.Analysis.integratedTranslationPointwise`, applied to the action of `K` on `Q`
  by right translation and to the restriction of `L.rightAction` to `K`, the right side is
  represented almost everywhere by `z ↦ ∫ a(k) φ(z k) dν(k)` for any representative `φ` of the
  class of `F`. By the previous lemma, `φ(z k)` may be replaced by `F(z k)` for almost every
  `z`.
- `integral_harrisUnitaryCompact_rightAction_mem`: if `H` is a closed subspace of
  `Lp ℂ 2 L.measure` invariant under `L.rightAction` and `u ∈ H`, then
  `∫ a(k) • L.rightAction k u dν(k) ∈ H`. The orthogonal projection onto `H` commutes with the
  Bochner integral (`ContinuousLinearMap.integral_comp_comm`) and fixes each integrand.
- `exists_finiteWeight_harrisUnitaryCompact_average_near`: if `ν` is positive on nonempty open
  sets, then for every `u ∈ Lp ℂ 2 L.measure` and `ε > 0` some finite weight `a` has
  `‖∫ a(k) • L.rightAction k u dν(k) - u‖ < ε`. The orbit `k ↦ L.rightAction k u` is
  continuous, so it stays within `ε/2` of `u` on a neighbourhood `U` of `1`. A normalized
  continuous weight `b` supported in `U` (`exists_normalized_weight`: `∫ b = ∫ |b| = 1`)
  gives an average within `ε/2` of `u` (`norm_integral_average_sub_le_of_support`). A finite
  weight `a` uniformly close to `b` (`dense_harrisUnitaryCompact_finiteWeights`) changes the
  average by at most `‖a - b‖ · ‖u‖ · ν(K) < ε/2`, because `L.rightAction k` is isometric.

## Source

Averaging a vector of a representation against `K`-finite functions on `K` to produce
`K`-finite vectors, and approximating by such averages, is the argument of N. Wallach,
*Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988, Lemma 1.4.7
(printed p. 28), where `H(γ) = π(α_γ) H` for the normalized character `α_γ` of a
`K`-type `γ`. The module uses arbitrary weights with finite-dimensional left-translation span
instead of characters, and derives their density from Stone–Weierstrass instead of the
Peter–Weyl theorem. The smoothness of the averages is differentiation under the integral sign;
the identification of the class of an average with the Bochner integral is Fubini–Tonelli.
