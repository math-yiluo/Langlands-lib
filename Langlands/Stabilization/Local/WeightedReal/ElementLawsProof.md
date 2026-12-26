# Transformation laws by passage to the regular limit

The theorem `elementLaws` proves `ElementLawsStatement`. It uses the convergence
of the modified perturbation sums and invariance of the modified correction
vectors under Levi conjugacy as hypotheses. The conventions are those of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, II.1.5 and V.1.3.

## Passage to the limit

The regular logarithms are dense by avoidance of the finitely many nonzero
restricted root hyperplanes. Thus the filter of approach to zero is nontrivial
and the limits used below are unique. The quotient density is pointwise linear
in the test, including the branch where the character forces zero. Eventual
integrability allows addition under each integral. Scalar multiplication
commutes with the integral as well. These identities pass through the finite
sum and then through the limit.

For Haar measures, pushforward by the equivalence from the Levi centralizer to
its image preserves the ratio of two Haar measures. This follows by writing
one measure as the Haar scalar times the other and pushing forward. The
quotient integral therefore changes by \(c(dg',dg)/c(dh',dh)\) by compatibility
with the Weil formula. This factor is independent of the perturbation and of
the Levi in the sum.

## Conjugation

The differential of inner conjugation intertwines the two adjoint operators,
so it also intertwines their Jordan semisimple parts. Invariance of the
moving determinant gives `realDiscriminantRoot_conj` even at nonsemisimple
points. The central perturbation commutes with twisted conjugation.

Put \(r=j(y)\) for the image of the Levi conjugator. Transport the given
isomorphism of neutral centralizers into the ambient group using both
inclusion equivalences. The resulting conjugation by \(r^{-1}\) preserves
the specified subgroup measures by functoriality of pushforward.
`conjugateMeasure` now gives the measure-preserving map on left quotients
induced by \(g\mapsto r^{-1}g\). On representatives the test argument stays
fixed, left Levi invariance preserves the volume weight, and the character
contributes \(\omega(r)^{-1}\). Triviality on the denominator is preserved
under conjugation, so this calculation includes the zero branch. The equality
of the correction vectors identifies the chamber products, leaving the same
character multiplier on the sum and on its limit.

## The full centralizer

If the character is nontrivial on the neutral denominator, each integrand is
zero. Otherwise let \(y\) centralize the Levi point. Lift it to a rational
point of the representing centralizer scheme. Normality of the identity
component implies that \(y\) normalizes the neutral denominator. The finite
rational component quotient gives a positive power \(y^n\) in that denominator.
Consequently \(\omega(j(y))^n=1\).

Conjugation by \(y^{-1}\) restricts to a continuous automorphism of the
denominator. Apply conjugation with its pushforward Haar measure, and apply
the change of measures formula to the same pair. If the integral is nonzero,
cancellation identifies \(\omega(j(y))^{-1}\) with the reciprocal of a
positive real Haar scalar. A nonnegative real number with positive integral
power equal to one equals one. This forces triviality on the full centralizer,
giving the vanishing assertion by contraposition without assuming unitarity.
