# Vanishing of determinant-weighted orbital integrals off the elliptic set

`kappaOrbitalIntegral_eq_zero_of_not_regularElliptic`: let `F` be a nonarchimedean local
field, `0 < n`, `κ` a continuous character of `F^×`, and `γ ∈ GL_n(F)` regular semisimple but
not elliptic. Let `f` be a measurable function on `GL_n(F)` whose integrals over the two-sided
translates `x U y` of the unipotent radical `U` of every two-block parabolic subgroup vanish,
for every Haar measure on `U`. Then the `κ`-orbital integral `kappaOrbitalIntegral κ γ ν f` is
zero, for any Haar measures and compatible quotient measure `ν` on the centralizer quotient.
The orbital integral carries the weight `κ(det g)` of the twisted orbital integrals of
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*, §3.4,
printed p. 140. It is defined to be zero unless `κ ∘ det` is trivial on the centralizer of `γ`.

## Proof

If `κ ∘ det` is not trivial on the centralizer, the integral is zero by definition. Otherwise:

1. *Two-block form.* `exists_twoBlock_of_regularSemisimple_of_not_regularElliptic` (module
   `Langlands.BaseChange.RegularSemisimpleLevi`) conjugates `γ` to `δ = g⁻¹ γ g`, a point of
   a two-block Levi subgroup whose block characteristic polynomials are coprime.
   Conjugation by `g` transports the centralizer and quotient measures
   (`TraceFormula.twistedCentralizerConj`, `TraceFormula.twistedQuotientConj`). It multiplies
   the weighted orbit function by the nonzero constant `κ(det g)⁻¹`, so it suffices to show
   that the weighted orbital integral at `δ` vanishes.
2. *Unipotent fibers.* Elements of the unipotent radical have determinant `1`, so the weight
   `κ ∘ det` is trivial on `U`. The weighted orbit function at `δ`, evaluated at `u x`, is
   therefore `κ(det x) f(x⁻¹ u⁻¹ δ u x)`. Its integral over `u ∈ U` is zero by
   `integral_unipotent_conj_eq_zero` (module `Langlands.BaseChange.CuspFormOrbitalVanishing`).
   That lemma changes variables by the map `u ↦ δ⁻¹ u⁻¹ δ u`, a continuous multiplicative
   equivalence of `U` (`BlockShape.twistContinuousMulEquiv`) because the blocks of `δ` have
   coprime characteristic polynomials. It then applies the constant-term hypothesis.
3. *Quotient integral.* `integral_leftQuotient_eq_zero_of_integrable_twoBlock` (module
   `Langlands.BaseChange.TwoBlockLeftQuotientVanishing`) shows that an integrable function on
   the centralizer quotient of `δ` whose unipotent fiber integrals all vanish has integral
   zero. If the weighted orbit function is not integrable, its integral is zero by convention.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*,
Introduction §g(a), printed p. 37, states the ordinary (unweighted) result for coefficients:
the orbital integral of a coefficient of a square-integrable representation vanishes at regular
nonelliptic elements. The statement here is the `κ`-weighted version for functions with
vanishing constant terms, and its proof is the two-block constant-term argument above, not a
proof taken from that source.
