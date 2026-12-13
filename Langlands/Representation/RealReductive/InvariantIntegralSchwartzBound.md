# Schwartz bounds for the invariant integral from the Levi reduction

Module `Langlands.Representation.RealReductive.InvariantIntegralSchwartzBound`.

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H`,
and `F_f = R.invariantIntegral 𝔥 P ν f` the invariant integral of a Schwartz function `f` on the
ρ-cover `H̃` for a positive system `P`. `H̃''` is the set of points of `H̃` where no imaginary
root character is `1` (`rhoCoverImaginaryRegularSet`), `σ` is `cartanLength` and `∂(u)` is the
iterated derivative along a word `u` in `𝔥 ∩ ⁰𝔤` (`rhoCoverIteratedDerivative`).

## Definitions

- `RealReductiveGroup.IsSeminormDominated d Ψ`: a function `Ψ` from functions on `⁰G` to
  `[0, ∞]` is bounded on the Schwartz space (for the Iwasawa coordinates `d`) by a constant
  times a finite sum of Schwartz seminorms `schwartzDerivativeSeminorm`. It is closed under
  `mono`, `zero`, `add`, `const_mul` (by a finite constant) and `finset_sum`.

## Main results

- `RealReductiveGroup.invariantIntegral_schwartzBound`: given integrability of the regular orbital
  weight (`RegularOrbitalWeightIntegrableStatement R`), the parametric regularity
  theorem on compact Cartan subgroups (`ParametricCompactCartanInvariantIntegralStatement`), the
  continuity of the constant term (`ConstantTermContinuityStatement`) and the reduction to the
  Levi factor (`InvariantIntegralLeviReductionStatement`): for every θ-stable `𝔥`, every positive
  system `P`, every word `u` and every `r ≥ 0` there are `C` and finitely many Schwartz seminorms
  `ν_i` such that for every Schwartz function `f` and every function `E` smooth on `H̃''` that
  agrees with `F_f` on the regular set,

  `sup_{x = (h, z) ∈ H̃''} (1 + σ(h))^r |∂(u) E(x)| ≤ C ∑_i ν_i(f)`.

  These are the Schwartz bounds of clause (a) of `InvariantIntegralRegularityStatement`
  (Wallach 1988, 7.4.10, printed pp. 249–250).
- `ParabolicPair.invariantIntegral_schwartzBound_of_levi`: the same for a positive system `Φ`
  adapted to a parabolic pair `P` whose split component is `𝔞 = 𝔥 ∩ 𝔭`.
- `ParabolicPair.isSeminormDominated_constantTerm_slice`: from clause (c) of the continuity of the
  constant term, `f ↦ sup_Y (1 + σ(exp Y))^r ν(D^k_Y f^{(P)}(· exp Y)(w))`, for a Schwartz
  seminorm `ν` on `⁰L` and the `k`-th derivative in `Y ∈ 𝔞 ∩ ⁰𝔤` of the constant term of the
  `K`-conjugation average of `f` along `w`, is dominated by Schwartz seminorms of `f` (for
  `r ≥ 0`; clause (c) is applied with the exponent `max(r, s)`, and both the weight and the
  seminorm `ν` grow with the exponent, `HarishChandraSchwartz.nu_mono`).
- `ParabolicPair.cartanLength_leviZeroToSlice_mul_splitZeroExp`: `σ(t exp Y) = σ(exp Y)` for `t`
  in the Cartan subgroup of the Levi Cartan of `⁰L`, since `t ∈ K` (`cartanLength_mul_exp_mul`).

## Proof

At each regular point of the chart, `continuous_of_isSmoothOnZeroGroup` supplies continuity
of the Schwartz function. The orbital weight hypothesis gives absolute convergence at that
point by `integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet`.

For `invariantIntegral_schwartzBound_of_levi`, the Levi reduction gives a constant `c` with
`F_f(h, z) = c (z e^{−ρ_P(Y)} / w) E^L((t, w), Y)` at the regular points, `h = t exp Y`, where
`E^L` is the smooth family of invariant integrals on `⁰L` given by the parametric theorem for
the family of constant terms `Y ↦ (m ↦ f^{(P)}(m exp Y))` (its hypotheses hold by
`ParabolicPair.constantTerm_family_hypotheses`).

Fix a regular point `x₀ = (t₀ exp Y₀, z₀)` and `w₀` with `(t₀, w₀)` in the ρ-cover of the Levi
Cartan subgroup. In the exponential chart, the chart identity of `InvariantIntegralLeviChart`
turns the formula into

`E(x₀ exp~ Y') = K₀ e^{λ(Y')} Θ((0, Y₀) + T Y')` near `0`,

with `K₀ = c z₀ e^{−ρ_P(Y₀)} / w₀`, a fixed linear functional `λ`, the linear map
`T Y' = (Y'_𝔨, Y'_𝔭)` and `Θ(e, a) = E^L((t₀, w₀) exp~ e, a)`, smooth on the open set where no
noncompact imaginary root character of `L` is `1`. Then:

1. `∂(u) E(x₀)` is the iterated directional derivative of this local model at `0`
   (`rhoCoverIteratedDerivative_mul_rhoCoverExp`, `lineDerivWord_eventuallyEq`).
2. The Leibniz bound `norm_lineDerivWord_mul_comp_affine_le` bounds it by `|K₀|` times a fixed
   combination of the mixed derivatives of `Θ` at `(0, Y₀)` along words of basis vectors.
3. `|K₀| ≤ |c| max(B, 0)` by `exists_bound_levi_prefactor`.
4. Each mixed derivative is a derivative on the ρ-cover of the Levi Cartan subgroup at
   `(t₀, w₀)` of the `𝔞₀`-derivative at `Y₀` of `E^L` (`lineDerivWord_ofFn`); the seminorm bound
   of the parametric theorem (with weight exponent `0`) bounds it by Schwartz seminorms on `⁰L`
   of the corresponding derivative of the constant term at `Y₀`.
5. `σ(t₀ exp Y₀) = σ(exp Y₀)`, so the weight `(1 + σ(h₀))^r` attaches to the constant-term
   seminorms at `Y₀`, which are bounded by their supremum over `Y`, a quantity dominated by
   Schwartz seminorms of `f` (`isSeminormDominated_constantTerm_slice` and the closure properties
   of `IsSeminormDominated`).

This bounds the weighted derivative at the regular points by a dominated quantity, and
`weightedNorm_le_of_regular` extends the bound to `H̃''`.

For a general positive system, a split-regular element of `𝔥 ∩ 𝔭` (`exists_cartan_splitRegular`)
gives a cuspidal parabolic pair with split component `𝔥 ∩ 𝔭`
(`exists_cuspidalParabolic_of_cartan_splitRegular`) and a positive system adapted to it
(`exists_adapted_cartanPositiveSystem`); the bound for that positive system is transferred to
`P` by `rhoCoverSchwartzSeminorm_le_transfer`.
