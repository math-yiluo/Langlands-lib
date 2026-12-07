# The spectral expansion of the geometric side for a centrally covariant real test

This module uses the notation of `HarrisTaylorCMKottwitzConstituentTrace`. `D` is central
simple unitary data over a CM field `F` with totally real subfield `E`, `σ = D.rationalInvolution`,
and `C` is a set of Harris signature charts for `D`. `H = G₁ × G(𝔸_f)`, where `G₁` is the
norm-one part of the real group `G(ℝ)`, and `Λ` is the rational subgroup of `H`. `V = L²(ν)` is
the `L²` space of the compact quotient `Λ \ H` for a measure `ν` compatible with the two-sided
Haar measure `μH` on `H`, `π` is the right regular representation of `H` on `V`, and
`α a = π(a, 1)` (`quotientRealAction`) are the real translations. `J` is a compact open subgroup
of `G(𝔸_f)`, and `hpos` is a proof that the similitude multiplier is positive on `G₁`.

Let `f : TestFunction σ χ` be a real test function and `w` a level-`J` Hecke element with
coefficients in a commutative ring `R` embedded in `ℂ` by `emb`. The Library's
`compactQuotientTest` combines them into a test function `f ⊗ φ_w` on `H`, and its integrated
action `B = quotientIntegratedAction … (f ⊗ φ_w)` on `V` is trace class with trace equal to the
geometric side `Γ.value` (`isTraceClass_compactQuotientTest`,
`geometricValue_eq_compactQuotientTrace`). A `QuotientSpectrum` `S` is a decomposition of `V`
as a Hilbert sum of irreducible closed `H`-invariant summands `P`, so the trace of `B` is the
absolutely convergent sum of the traces of its compressions to the summands
(`QuotientSpectrum.trace_hasSum`).

This module computes each of these terms when `f` is covariant under the whole real centre
(`IsCentrallyCovariant D f`, as produced by the module `HarrisTaylorCMKottwitzCentreProjection`), and the
traces of `f` on the `RealRepresentation`s with central character `χ⁻¹` are prescribed: each
term is zero or is the prescribed trace `t(ρ_P)` of a real constituent `ρ_P` of `P` times the
trace of the finite test on the multiplicity space of `ρ_P` in `P`. This is the regrouping, in
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*
(Invent. Math. 108, 1992), §4, printed pp. 660–661, of the trace of `f ⊗ φ` on the discrete
spectrum into the spectral side (4.1), a sum over automorphic representations `π = π_∞ ⊗ π_f`
of the multiplicity times `tr π_∞(f) · tr π_f(φ)`, in which only representations whose real
central character is `χ⁻¹` contribute.

## Definitions and results

* `exists_norm_eq_one_of_ne_bot hW0`: a nonzero subspace of a complex normed space contains a
  unit vector.
* `exists_realIntegratedOperator D μH ν hν f μ₁`: for a Haar measure `μ₁` on `G₁`, there is a
  bounded operator `X` on `V` with `X x = ∫ f(a) α(a) x dμ₁(a)` for every `x`.
* `exists_finiteIntegratedOperator D μH ν hν J χ emb hJ w μf`: for a Haar measure `μ_f` on
  `G(𝔸_f)` and a finitely supported function `w` on `G(𝔸_f)/J`, there is a bounded operator `Y`
  on `V` with `Y x = ∫ φ_w(g) π(1, g) x dμ_f(g)` for every `x`, where `φ_w` is the finite test
  `compactFiniteTest` of `w`.
* `summandGeometricTerm D μH ν hν J f emb hJ w S P` (definition): the term of the summand `P`,
  namely the trace `S.traceCompression P B` of the compression to `P` of the integrated action
  `B` of the compact quotient test `f ⊗ φ_w` on `V`.
* `geometricValue_hasSum_constituentTraces D C μH ν hν J hpos hG hχ f hcov emb hJ w μ₁ μf hvol
  hμ t htrace Γ S Y hY` (**spectral expansion of the geometric side**). Assume that the rational
  group scheme is connected reductive (`hG`), that `χ` is continuous, and that `f` is centrally
  covariant. Let `μ₁` and `μ_f` be Haar measures on `G₁` and `G(𝔸_f)` with `μ_f(J) = 1` whose
  product is carried to `μH` by the orbit product coordinates (`hμ`). Let `t` be a function on
  `RealRepresentation.{0, 0, 0, 0} D C` such that every `P` with central character `χ⁻¹`
  satisfies `P.HasTrace μ₁ f (t P)`. Let `Γ` be a `GeometricSide` for `f` and the finite test
  `emb ∘ w`, `S` a `QuotientSpectrum`, and `Y` a bounded operator on `V` with
  `Y x = ∫ φ_w(g) π(1, g) x dμ_f(g)` for every `x` (one exists by
  `exists_finiteIntegratedOperator`). Write `c(P) = summandGeometricTerm … P`. Then:
  1. `∑ ‖c(P)‖` converges, and `c` sums to `Γ.value`;
  2. for every summand `P`, either `c(P) = 0`, or there are the following data: a complete
     subspace `W ≤ P` of level-`J` vectors (`quotientLevelFixed`) that is invariant and
     irreducible under `α`; a unit vector `w₀ ∈ W`; a `RealRepresentation.{0, 0, 0, 0} D C` `ρ`
     with central character `χ⁻¹`; and a unitary equivalence `e : W ≃ ρ.Space` with
     `e (α a y) = ρ(a) (e y)` for `a ∈ G₁`. With these data,
     `c(P) = t ρ · multiplicityTrace S P W hW hWirr w₀ hw₀ Y`, where `multiplicityTrace` is the
     trace of `Y` compressed to the multiplicity space of `W` in `P` (the closed subspace of `P`
     formed by the values at `w₀` of the bounded real intertwiners from `W` into `P`).

## Proofs of the integrated operators

`exists_realIntegratedOperator` and `exists_finiteIntegratedOperator` apply the Library's
`integratedIsometricAction` to the actions `a ↦ α a` of `G₁` and `g ↦ π(1, g)` of `G(𝔸_f)` on
`V`. These actions preserve norms (`norm_quotientRightRegular_apply`) and have continuous
orbits (`continuous_quotientRightRegular_apply`). The real test is continuous with compact
support, and so is `φ_w` (`compactFiniteTest`), so both are integrable.

## Proof of `geometricValue_hasSum_constituentTraces`

Let `B` be the integrated action of the compact quotient test. It is trace class
(`isTraceClass_compactQuotientTest`) with `operatorTrace B = Γ.value`
(`geometricValue_eq_compactQuotientTrace`), so `QuotientSpectrum.trace_hasSum` gives the
summability and the sum. Fix a summand `P`.

* If `P` contains no nonzero level-`J` vector, then `c(P) = 0` by
  `traceCompression_eq_zero_of_inf_levelFixed_eq_bot`.
* Otherwise `exists_irreducible_real_le_summand` (which uses `μ_f(J) = 1` and `hμ`) gives a
  nonzero closed subspace `W` of the level-`J` vectors of `P`, invariant and irreducible under
  `α`. Choose a unit vector `w₀ ∈ W` by `exists_norm_eq_one_of_ne_bot`. Then
  `exists_integral_traceClass_levelFixed` gives a trace-class operator `X_W` on `W` with
  `X_W y = ∫ f(a) α(a) y dμ₁(a)` for `y ∈ W`. Moreover, either `X_W = 0`, or
  `operatorTrace X_W = t ρ` for a `RealRepresentation` `ρ` with central character `χ⁻¹` that is
  unitarily equivalent to `W` on `G₁`. The Library's `traceCompression_eq_mul` gives
  `c(P) = operatorTrace X_W · multiplicityTrace S P W hW hWirr w₀ hw₀ Y`. In the first case
  this is `0`, and in the second it is `t ρ · multiplicityTrace … Y`.

## Sources

* R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §4, printed pp. 660–661, equation (4.1).
