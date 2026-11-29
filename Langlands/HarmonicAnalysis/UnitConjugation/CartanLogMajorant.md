# Integrability of the logarithmic majorant after Weyl integration

`integrableOn_logPower_div_sqrt_of_cartanWeyl` treats a nonnegative
discriminant that pulls back along a Cartan orbit map. The ambient weight
is a power of one plus the absolute log of the discriminant, divided by
its square root. The inputs include the Weyl identity, a normalized
orbital bound for the cutoff, and integrability of a small negative
power of the discriminant on the bounded, finite-measure set of
contributing Cartan parameters.

The proof factors the Weyl density as the square of the square-root
discriminant. Multiplying the ambient weight by one square root leaves
just the logarithmic factor at regular parameters, and gives zero when
the discriminant vanishes. The remaining square root normalizes the
orbital integral of the cutoff. The negative-power estimate gives
integrability of the logarithmic factor, so the one-Cartan Tonelli
argument gives integrability of the ambient weight.

`integrableOn_of_ae_finite_saturations` applies finite-union integrability
when the saturations cover almost every point of the cutoff.

The cancellation uses the discriminant factors in Harish-Chandra,
*Harmonic Analysis on Reductive \(p\)-adic Groups* (1970), Part VIII §3,
printed pp. 101–103. The Lie algebra Weyl formula appears in
*Admissible Invariant Distributions on Reductive \(p\)-adic Groups*
(1999), §1.3, Lemma 1.8.
