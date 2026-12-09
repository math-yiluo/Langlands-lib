# Gårding vectors of representations of groups in Banach algebras

Module: `Langlands.Analysis.GardingVectors`.

Let `𝔸` be a complete normed real algebra and `j : G →* 𝔸` a continuous homomorphism from
a Hausdorff topological group `G` whose σ-algebra is the Borel σ-algebra (`BorelSpace G`),
with a Borel measure `μ`. The compact subgroups `K` used for averaging in the last section
likewise carry their Borel σ-algebras and Borel probability measures `ν`. These Borel
conventions make continuous scalar integrands measurable, which the existence of the
integrals below uses. Let `π : G →* (V →L[ℂ] V)` act on a complete
Hausdorff locally convex complex space `V`, with jointly continuous action map
`(g, v) ↦ π g v`. This module studies the Gårding vectors

`π(F ∘ j) w = ∫_G F(j g) π(g) w dg`

for smooth compactly supported test functions `F` on `𝔸` whose support lies in the group
of units. In applications `G` is a real reductive group embedded in the units of `𝔸`. Two
facts are proved. Gårding vectors of `w` approximate `w` (Gårding's construction; see
Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter III). Averages over a compact
subgroup of Gårding vectors can be differentiated along one-parameter subgroups, and the
derivative is a finite sum of such averages, so their linear span is stable under these
derivatives. The integrals are the weak integrals of
`Langlands.Analysis.LocallyConvexWeakIntegral`. The arguments are written for this module.

## Difference quotients of test functions (section `Quotient`)

- `testDerivFamily F Z b a s`: the value `dF_{b exp(sZ) a}(b Z exp(sZ) a)`, defined with
  Mathlib's `fderiv` for any `F`; for `C¹` functions `F` it is the derivative of
  `s ↦ F(b exp(sZ) a)`.
- `testQuotient F Z t b a = ∫₀¹ testDerivFamily F Z b a (t u) du`, an interval integral
  defined for any `F`; for `C¹` functions `F` and `t ≠ 0` it is the difference quotient
  (`testQuotient_eq` below).
- `hasDerivAt_testDerivFamily`, `continuous_testDerivFamily`: for `C¹` functions `F`, the
  derivative is correct and depends continuously on `(b, a, s)`.
- `continuous_testQuotient`: for `C¹` functions `F`, `(t, b, a) ↦ testQuotient F Z t b a` is
  continuous. This uses continuity of parametric interval integrals.
- `testQuotient_eq`: for `C¹` functions `F` and `t ≠ 0` it equals
  `t⁻¹ (F(b exp(tZ) a) − F(b a))`. This is the fundamental theorem of calculus after the
  substitution `s = t u`.
- `testQuotient_zero`: for any `F`, at `t = 0` it equals `dF_{ba}(b Z a)`.
- `testQuotient_eq_zero`: for any `F`, it vanishes when `b exp(t u Z) a` stays outside the
  support of `F` for `u ∈ [0, 1]`.

## Exponential helpers

`exp_add_of_commute_real`, `exp_mul_exp_neg_real`, `exp_neg_mul_exp_real` and
`continuous_exp_smul` give the facts about `NormedSpace.exp` that are needed, for an algebra
over `ℝ`. They follow from the infinite radius of the exponential series and from the
derivative of `s ↦ exp(sZ)`. `real_smul_eq_ofReal_smul` turns real scalar multiplication
into complex scalar multiplication in a space with `IsScalarTower ℝ ℂ V`.

## Gårding vectors (section `Garding`)

- `gardingVector μ π j F w`: the weak integral `∫ F(j g) π(g) w dμ(g)`.
- `IsGardingTest F`: `F` is `C^∞`, has compact support, and its support consists of units.
- `leftDeriv Y F`: the function `a ↦ dF_a(Y a)`, defined with Mathlib's `fderiv` for any `F`.
  `IsGardingTest.leftDeriv` shows that it is again a test function when `F` is one, and
  `tsupport_leftDeriv_subset` shows `tsupport (leftDeriv Y F) ⊆ tsupport F` for every `F`.
- `HasWeakIntegral.garding_translate`: let `μ` be left-invariant. If `y` is a weak integral of
  `g ↦ F(j g) π(g) w`, then `π(x) y` is a weak integral of `g ↦ F(j(x⁻¹) j g) π(g) w`, by the
  change of variables `g ↦ x g`.
- `hasWeakIntegral_gardingVector`, `IsGardingTest.hasWeakIntegral`: let the Borel measure `μ`
  be finite on compact sets, let `π` act jointly continuously (`(g, v) ↦ π(g) v` continuous) and let `j` be
  continuous. Then `gardingVector μ π j F w` is a weak integral of `g ↦ F(j g) π(g) w` when
  `F` is continuous and `j⁻¹(tsupport F)` is compact. For test functions this holds under the
  hypothesis `hjp`: preimages under `j` of compact sets of units are compact.
- `map_gardingVector`: let `μ` be left-invariant and finite on compact sets, and, as in the
  previous item, let `π` act jointly continuously, `j` be continuous, `F` continuous and
  `j⁻¹(tsupport F)` compact. Then
  `π(x) π(F ∘ j) w = π(F(j(x⁻¹) ·) ∘ j) w` for every `x ∈ G`.

### Density (section `Density`)

`mem_closure_gardingVector`: let `𝔸` be finite-dimensional, `μ` finite on compact sets and
positive on nonempty open sets, `π` jointly continuous, `j` inducing, and `hjp` as above.
Then every `w` lies in the closure of its Gårding vectors `gardingVector μ π j F w` with `F`
a test function. Proof: given a continuous seminorm `p` and a neighbourhood of `1` in
`G` on which `p(π(g) w − w)` and `p(i (π(g) w − w))` are small, choose a smooth bump function
`f ≥ 0` at `1 ∈ 𝔸`. Its support lies in the units and in a neighbourhood of `1` whose
preimage under `j` is that neighbourhood of `1` in `G`. Normalise `f` so that
`∫ f(j g) dg = 1`. Then `π(F ∘ j) w − w` is the weak integral of `F(j g)(π(g) w − w)`, and
the seminorm estimate of weak integrals bounds `p(π(F ∘ j) w − w)`.

### Derivatives of averaged Gårding vectors (section `Derivative`)

Let `𝔸` be finite-dimensional with the basis `Y_i = Module.finBasis ℝ 𝔸 i` chosen by Mathlib. Let
`ι : K →* G` be a continuous homomorphism from a compact Hausdorff group with a
left-invariant probability measure `ν`, and `σ = π ∘ ι`.

- `adjointCoord j ι hjι Z i`: the continuous function
  `k ↦ i-th coordinate of j(ι k⁻¹) Z j(ι k)`.
- `tendsto_compactAverage_gardingVector`: suppose `e : ℝ → G` satisfies
  `j(e t) = exp(t X)`, `μ` is left-invariant and finite on compact sets, `π` acts jointly
  continuously, `j` is continuous, and `hjp` holds.
  Then for every test function
  `F`, every `c ∈ C(K, ℂ)` and every `w`, the vector `v = ∫_K c(k) σ(k) π(F ∘ j) w dk`
  satisfies

  `t⁻¹ (π(e t) v − v) → Σ_i ∫_K c(k) a_i(k) σ(k) π(leftDeriv Y_i F ∘ j) w dk`

  as `t → 0` with `t ≠ 0`, where `a_i = adjointCoord j ι _ (−X) i`.

  Proof: `π(e t) σ(k) π(F ∘ j) w` is the Gårding vector of `F(j(ι k⁻¹) exp(−tX) ·)`. So for
  `t ≠ 0` the difference quotient is the `K`-average of the Gårding vectors of
  `a ↦ testQuotient F (−X) t (j(ι k⁻¹)) a`. For `(t, k) ∈ [−1, 1] × K` these integrands are
  supported in the fixed compact set `j⁻¹(exp([−1, 1] X) j(ι K) tsupport F)` and depend
  jointly continuously on `(t, k, g)`. Two applications of continuity of parametric weak
  integrals (first over `G`, then over `K`) give continuity in `t ∈ [−1, 1]`. At `t = 0`,
  `testQuotient_zero` and the expansion `j(ι k⁻¹)(−X) j(ι k) = Σ_i a_i(k) Y_i` identify the
  limit with the stated sum.

Consequently, the span of the averages `∫_K c(k) σ(k) π(F ∘ j) w dk`, over all test
functions `F`, all `c` and all `w`, is closed under the derivatives
`lim t⁻¹ (π(e t) v − v)`.
