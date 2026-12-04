# The reflection \(t\mapsto -t\) of \(k((t))\) and of the end traits

The module `Langlands.Correspondence.Laumon.LaurentSeriesReflection` constructs
the reflection \(t\mapsto -t\) of the field of Laurent series \(k((t))\). It
shows that the reflection restricts to the coordinate reflection
`endFieldReflection k` of the end field (module
[`LocalFourierInverse`](LocalFourierInverse.md)). It extends the reflection to
the separable closure of \(k((t))\) and to the separable generic closure
`endGenericClosure k`, and proves that conjugation by these extensions commutes
with the restriction map `completionRestriction k` from
\(\operatorname{Gal}(k((t))^{\mathrm{sep}}/k((t)))\) to the Galois group of the
henselian end.

## Origin

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), defines the automorphism
\(a\colon\pi\mapsto-\pi\) of a henselian trait immediately before Théorème
(2.4.3), p. 163. Its pullback enters the quasi-inverse \(a^*\mathcal F(-)(1)\)
of (2.4.3)(i)c), p. 163, and the composition isomorphism (2.5.6), p. 169.
The constructions of this module are the following. On the completion
\(k((t))\) the reflection is the coefficientwise substitution
\(\sum a_n t^n\mapsto\sum(-1)^n a_n t^n\). The module proves that this
substitution restricts to the coordinate reflection of the henselian end field
\(\mathrm{endField}\,k\), the separable closure of \(k(t)\) in \(k((t))\). It
also extends the substitution to separable closures compatibly with the
restriction map from the completion.

## Declarations

In the namespace `Langlands.Henniart.Laumon`:

- `laurentRescale c`, for a unit \(c\) of a commutative ring \(R\), is the ring
  endomorphism \(\sum a_n t^n\mapsto\sum c^n a_n t^n\) of \(R((t))\)
  (`laurentRescale_coeff`), the Laurent analogue of Mathlib's
  `PowerSeries.rescale` (`laurentRescale_ofPowerSeries`).
  `laurentRescale_laurentRescale` and `laurentRescale_one` give the composition
  law, and `laurentRescaleEquiv c` is the resulting ring automorphism with
  inverse the rescaling by \(c^{-1}\).
- `valued_laurentRescale`: over a field, rescaling preserves the \(t\)-adic
  valuation.
- `laurentReflection k` is `laurentRescaleEquiv (-1)` on \(k((t))\). It is an
  involution (`laurentReflection_laurentReflection`) and preserves the
  valuative relation (`laurentReflection_vle_iff`). It fixes constants and
  sends \(t\) to \(-t\) (`laurentReflection_ofPowerSeries_C`,
  `laurentReflection_ofPowerSeries_X`).
- `ratFuncReflection k` is the reflection \(p(t)\mapsto p(-t)\) of \(k(t)\),
  induced on the fraction field by Mathlib's `Polynomial.algEquivAevalNegX`.
  `algebraMap_comp_ratFuncReflection` states that `laurentReflection k`
  restricts to it on \(k(t)\).
- `laurentReflection_mem_endField_iff`: the reflection maps the separable
  closure `endField k` of \(k(t)\) in \(k((t))\) onto itself.
- `laurentReflection_endField` (**restriction**): on `endField k` the
  reflection is `endFieldReflection k`.
- `sepClosureRingEquiv τ₀` extends a ring isomorphism \(\tau_0\colon K\simeq K'\)
  to an isomorphism of separable closures \(\Omega\simeq\Omega'\), and
  `sepClosureRingEquiv_algebraMap` states that it extends \(\tau_0\).
- `laurentClosureReflection k` is this extension of `laurentReflection k` to
  `SeparableClosure (LaurentSeries k)`
  (`laurentClosureReflection_algebraMap`,
  `laurentClosureReflection_algebraMap_endField`).
- `laurentClosureReflection_mem_endGenericClosure_iff`: it maps
  `endGenericClosure k` onto itself. `endClosureReflection k` is the
  restriction, and `endClosureReflection_algebraMap` states that it extends
  `endFieldReflection k`.
- `completionRestriction_semilinearAutCongr` (**conjugation**): for
  \(\sigma\in\operatorname{Gal}(k((t))^{\mathrm{sep}}/k((t)))\), restricting
  \(\hat\rho\,\sigma\,\hat\rho^{-1}\) to the generic closure gives
  \(\rho\,(\sigma|)\,\rho^{-1}\). Here \(\hat\rho\) is
  `laurentClosureReflection k`, \(\rho\) is `endClosureReflection k`, and
  conjugation is `semilinearAutCongr` (module
  `Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport`).

## Proofs

`laurentRescale` is defined coefficientwise. Multiplicativity compares the
Cauchy sums term by term: rescaling does not change supports, and
\(c^{i+j}=c^ic^j\). The valuation statement uses Mathlib's criterion
`LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero`: the valuation is at most
\(D\) exactly when the coefficients below a bound vanish, and rescaling by a
unit does not change which coefficients vanish.

On \(k(t)\) the two ring homomorphisms \(k(t)\to k((t))\) are equal by
`IsLocalization.ringHom_ext` and `Polynomial.ringHom_ext`: both fix constants
and send \(t\) to \(-t\). Preservation of `endField k` follows from
`IsSeparable.of_equiv_equiv`. To identify the restriction, the restriction
maps the end ring into itself, because it sends the power series \(f\) to
`PowerSeries.rescale (-1) f`. It is local, because it preserves the constant
coefficient, and it sends the uniformizer to its negative while fixing the
constants. By uniqueness (`existsUnique_endRingReflection`) it is
`endRingReflection k`. The two field maps then agree on the fraction field
by `IsLocalization.ringHom_ext`.

`sepClosureRingEquiv τ₀` makes \(\Omega'\) a separable closure of \(K\)
through \(\tau_0\), and then applies the uniqueness isomorphism
`IsSepClosure.equiv`. The conjugation statement is pointwise, because
`completionRestriction k` is restriction of automorphisms
(`AlgEquiv.restrictNormalHom_apply`) and `endClosureReflection k` is the
restriction of `laurentClosureReflection k`.
