# Integration over `P(F) \ G(𝔸)¹` with the split component outside

Module `Langlands.Global.AdelicParabolicQuotientSplitIntegral`, namespace
`Langlands.Global.StandardParabolicFamily`.

Let `fam` be a standard parabolic family of `G` over a number field `F`, `P = M U` the standard
parabolic subgroup of an index `J`, `B` the relative positive split component (a copy of
`A_P^G`, `relativePositiveSubgroup`), and `K` an Iwasawa compact subgroup for the minimal
parabolic. Lapid (2011, §5.2, p.320) integrates over `P(F) \ G(𝔸)¹` by integrating first over
`M(F) \ M(𝔸)¹ × K` and then over `A_P^G` (the computation behind his Lemma 5 (2), p.321, where the
inner integral is evaluated by formula (11)). This module supplies that order of integration. The
statements are derived from the Iwasawa integration formula of the module
`Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates`; they are not quoted from the
literature.

## Results

* `integral_shell_eq_integral_split` (measure theory). Let `Φ` be integrable on
  `(N × (B × M)) × K` for a product measure `(dn × (db × dm)) × dk` with `dn` a probability
  measure and `db`, `dm`, `dk` s-finite, and suppose `Φ((n, (b, m)), k) = g(b)(m, k)` does not
  depend on `n`. Then `g(b)` is integrable for `dm × dk` for almost every `b`, and
  `∫ Φ = ∫ (∫ g(b) d(dm × dk)) db`.
  Proof: reassociate the product to `N × (B × (M × K))` (a measure-preserving equivalence, which
  uses the s-finiteness of the factors), remove the factor `N` of mass one, and apply Fubini's
  theorem to `B × (M × K)`.
* `ae_of_ae_nnreal_smul`: a property holding almost everywhere for `c • μ`, `c > 0`, holds almost
  everywhere for `μ`.
* `leviCompactMeasure J hK`: the measure on `M(𝔸)¹ × K` that is the product of the Haar measure
  restricted to the chosen fundamental domain of `M(F)` in `M(𝔸)¹` and the Haar probability
  measure of `K`.
* `exists_integral_parabolicQuotient_eq_split`. There is `c > 0` such that for every measurable
  function `f` on `G(𝔸)`, left invariant under `P(F)` and under `U(𝔸)` and integrable on
  `P(F) \ G(𝔸)¹` for the quotient of the Haar measure:
  - for Lebesgue-almost every `x ∈ ℝ^{Δ_P}` the function `(m, κ) ↦ f(b(x) m κ)` is integrable for
    `leviCompactMeasure`, where `b(x)` is the image in `G(𝔸)` of the point of `B` with coroot
    coordinates `x` (`relativeSplitPoint`, `relativeSplitCoordinatesEquiv`);
  - `∫_{P(F) \ G(𝔸)¹} f = c ∫ δ(x) (∫ f(b(x) m κ) d(m, κ)) dx`, with `δ` the modular density in
    coroot coordinates (`relativeSplitCoordinateDensity`).

  Proof: `integral_parabolicQuotient_eq_shellCoordinates` writes the integral in the coordinates
  `((n, (b, m)), κ) ↦ n b m κ`, where `n` runs over a fundamental domain of `U(F)` in `U(𝔸)` of
  mass one (`isProbabilityMeasure_restrict_fundamentalDomain`). By the invariance under `U(𝔸)`
  the integrand does not depend on `n`, so `integral_shell_eq_integral_split` applies. The
  integral over `B` against the Haar measure with the modular density is `c` times the Lebesgue
  integral in coroot coordinates (`integral_relativePositive_eq_coroot`); the same change of
  variables transports the almost-everywhere statement, since the density is positive
  (`relativeSplitCoordinateDensity_eq`).
