# Integration of the compact Weyl sum

Let $G$ be connected and $T$ the compact Cartan subgroup attached to a
compact Cartan subalgebra. Fix Borel structures, Haar measure $\mu$ on
${}^0G=G$, and probability Haar measure $\tau$ on $T$. Write $W$ for
`compactWeylGroup`.

`cartanMoment_ne_of_weyl_sum` takes a continuous function $\psi$ on $T$
with nonzero integral and a scalar $c\ne 0$. It assumes that on regular
$t$ the integrand in `cartanMoment` equals
$$
  c\sum_{w\in W} \psi(w^{-1}\cdot t).
$$
It concludes that the moment is nonzero. The hypothesis concerns the
whole product of the absolute Weyl discriminant, the value of $\Theta$
and the full conjugation integral of $f$. It requires no extension of
those individual factors across the singular set.

## Proof

* `ae_isRegular_compactCartanSubgroup` uses surjectivity of the Cartan
  exponential to show that $T$ is connected. Its image in the units of
  the ambient algebra is compact and hence closed. The Weyl discriminant
  numerator is polynomial, and `cartanRegularExponential` supplies a
  regular element by exponentiating a regular Cartan direction at a small
  nonzero time. The numerator is therefore nonzero somewhere on the
  unique component. Analytic Haar nullity on the closed linear group,
  applied to the pushforward of Haar measure, gives regularity almost
  everywhere on $T$. This step allows arbitrary Haar measure on $T$.
* `measurePreserving_compactWeylConjugation` pushes $\tau$ forward by a
  continuous group automorphism. The result is again a probability Haar
  measure, so uniqueness gives equality with $\tau$.
* Restriction to the regular set now leaves the measure unchanged. Each
  summand is integrable by continuity on the compact group and has the
  same integral as $\psi$. Thus the integral of the product is
  $c\,|W|\int_T\psi\,d\tau$, nonzero since $W$ is a finite group.

## Source and conventions

This is the integration step in a derived form of the Fourier pairing in
Wallach, *Real Reductive Groups I* (1988), §8.7.3, printed p. 325,
especially (1). Compare the identity limit in §7.6.1, pp. 254–255, its
conclusion on p. 259, and the Fourier expansion in §7.7.2, p. 260.
Here the function $\psi$ can already include the character factor with
the desired sign of the frequency. The pointwise hypothesis incorporates
the denominator and any sign or normalization constant. The convention
of `CuspidalCartanMoment` uses $x^{-1}tx$ and retains the full Weyl
order, with no division by $|W|$. No trace realization of $\Theta$ enters
this calculation.
