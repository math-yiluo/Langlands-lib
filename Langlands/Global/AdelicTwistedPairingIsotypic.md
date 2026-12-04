# Isotypic forms in the `Q`-term of Lapid's twisted integral

Module `Langlands.Global.AdelicTwistedPairingIsotypic`, namespace
`Langlands.Global.ArthurTruncation`.

The module collects three facts about the `Q`-term of Lapid's `ω`-twisted integral
`I_P(φ, ψ, τ̂_P, T, ω)` (Lapid 2011, §5.2, p.320) that are used to prove its polynomial exponential
dependence on `T` (Lapid's Lemma 5 (2), p.321). In that proof the integral over
`M_Q(F) \ M_Q(𝔸)¹` is evaluated by formula (11) for the Levi subgroup, and the integral over the
split component is a cone integral whose exponent is determined by the exponents of the two forms
along `A_Q`. The statements below are derived from the Library and are not quoted from the
literature.

Throughout, `𝓕` is the canonical standard parabolic family, `Q` the standard parabolic subgroup
with `Δ_0^Q = SQ ⊆ Δ_0`, `A_Q` its positive split component, and `Λ^{T,Q}` the relative truncation
(`relativeTruncation`).

* `exists_pureOrbit_relativeTruncation`. Let `ϕ` be a continuous function on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)` whose constant term along `Q` is `∑_j f_j` with every `f_j` of polynomial
  orbits of degree at most `n` for one exponent `κ` along `A_Q` (`HasPolynomialOrbit`). Then for
  every `y ∈ G(𝔸)` there is a polynomial function `p` of degree at most `n` on `Hom(X(P_Q), ℝ)`
  with `Λ^{T,Q}ϕ(a y) = a^κ p(log a)` for all `a ∈ A_Q`.
  Proof: `relativeTruncation_mem_splitOrbitSpace` (module
  `Langlands.Global.AdelicRelativeTruncationSplitOrbit`) for the constant family of exponents `κ`
  puts `a ↦ Λ^{T,Q}ϕ(a y)` in `splitOrbitSpace`, whose elements are sums `∑_j a^κ p_j(log a)`
  (`exists_eq_sum_splitOrbitMap_of_mem`); take `p = ∑_j p_j`.

* `twistedPairingIntegrand_finsetSum`. For finite families `f_a`, `f'_b` of continuous functions
  left invariant under the rational points of the unipotent radicals of the standard parabolic
  subgroups contained in `Q`, the integrand of the `Q`-term satisfies
  `integrand(∑_a f_a, ∑_b f'_b) = ∑_a ∑_b integrand(f_a, f'_b)` pointwise
  (`relativeTruncation_finsetSum`).

* `exists_mem_eq_integral_splitPairing`. Let `ϕ`, `ψ` be continuous functions on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)`, `U` a finite-dimensional space of functions on `𝔞_0` and `C₀ ⊆ 𝔞_0`.
  Suppose that for every `g ∈ G(𝔸)` there is `P_g ∈ U` with
  `∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q}ϕ(m g) conj(Λ^{T,Q}ψ(m g)) dm = P_g(T)` for all `T ∈ C₀` (quotient of
  the Haar measure; this is the form of the conclusion of
  `RelativeTruncatedInnerProductPolyExpStatement`, with `U` a space of polynomial exponential
  functions). Let `x` be a vector of coroot coordinates with split point `b(x)`, and suppose that
  `splitPairing … T ϕ ψ x`, the function
  `(m, κ) ↦ Λ^{T,Q}ϕ(b(x) m κ) conj(Λ^{T,Q}ψ(b(x) m κ))`, is integrable on `M_Q(𝔸)¹ × K`
  (`leviCompactMeasure`) for every `T ∈ C₀`. Then there is `q ∈ U` with
  `∫ splitPairing … T ϕ ψ x = q(T)` for all `T ∈ C₀`.
  Proof: `b(x)` is the image of a point of `A_Q` and commutes with `M_Q(𝔸)`
  (`commute_positiveSplitComponent_levi`), so `b(x) m κ = m (b(x) κ)`. By Fubini the integral is
  the integral over `κ ∈ K` of the integral over the fundamental domain of `M_Q(F)` in
  `M_Q(𝔸)¹` at `g = b(x) κ`. The latter is the integral over the quotient
  (`LeftCosetSpace.integral_quotientMeasure`; the integrand is measurable and left invariant under
  `M_Q(F)` by `measurable_relativeTruncation` and `relativeTruncation_rationalParabolic_mul`), hence
  equals `P_{b(x) κ}(T)`. The integral over `K` of the family `P_{b(x) κ} ∈ U` agrees on `C₀` with
  an element of `U` by `Langlands.Analysis.exists_mem_eq_integral_on`.
