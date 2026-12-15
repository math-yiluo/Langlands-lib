# Mixed degree on maps to the dual

Let $A$ have dimension $d+1$ over a field and fix a line bundle $L$ on $A$.
For a dual witness $W$ and the usual duality prerequisites, `DualWitness.mixedDegree`
is the rational linear functional on $\operatorname{Hom}^0(A,A^\vee)$ whose
value on an actual map $f$ is the coefficient of $t^d$ in the difference of
the Euler polynomials of the diagonal Poincaré bundle for $f$ and the trivial
bundle, both twisted by powers of $L$. The multiplicativity of the bundle class
in `PolarizationRayPositivityProof` and tensor additivity from
`MixedEulerCoefficientScaling` give additivity. Extension of scalars gives
the functional.

Over an algebraically closed field, for ample $L$ and any nonzero rational
homomorphism $g:A\to B$, `DualWitness.mixedDegree_pullback_pos` gives
strict positivity on the pullback of any rational polarization of $B$.
An integral representative of $g$ scales the pullback by the square of a
nonzero integer. Clearing the polarization denominator contributes a positive
integer. `poincareDiagonalHomPullbackIso` then identifies the bundle with the
pullback of the ample diagonal bundle of the actual polarization. Its ampleness
follows by base change to the identity geometric point and descent along the
resulting isomorphism.

The geometric argument generalizes `NonzeroPullbackPowerSection` and
`NonzeroEndomorphismMixedEulerPositiveProof` to two abelian schemes and
independent ample bundles. A nonzero map has an image point outside the
closed unit section. A section of a positive power on the target frames that
point and fails to frame the unit. Its pullback therefore satisfies the
hypotheses of `mixedLineBundleEulerCoefficient_pos_of_section`. Scaling
back from the power proves `mixedEuler_pos_of_nonzero_hom`.
