# Point measures and the unit deformation on the original center

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120 and II.1.2, pp. 185–186 motivate the use of orbital
measures as generators. The deformation comes from II.1.5, pp. 194–196.
The choice of generators as a range and the use of a graph for the joint
integral and its value are internal constructions.

## From points to geometric distributions

For an `OrbitalSpace` $O$, `Relevant` consists of points $x$ where the
character $\omega$ is trivial on the stabilizer. `PointMeasures` supplies
one orbit measure at each such point and the condition that integration
annihilates the kernel of the test map. This fixes all scalars. The
uniquely represented distribution is `value`. Uniqueness gives `hasValues`
for its range at every label.

Suppose the label space is locally compact, totally disconnected and
Hausdorff. The closure of the orbit of $x$ lies in the closed fiber at
$\pi(x)$ by invariance and continuity. The support theorem for the orbit
measure and `fiberSupport` then give `localize`. Thus the span of the
values lies in the geometric space. When $\omega$ is unitary, `valueCoverage`
and `geometricAt_le_span` give the reverse inclusion fiber by fiber. The
motion of labels under translation carries the local distribution into
the space at the translated label by `onDist_local`. In particular the
translate belongs to the same global span.

## Joint values on the original center

For $H$ and a distribution $\gamma$, `originalPairs` uses an optional
Levi index. The extra index has coefficient one and integral equal to the
ordinary form of $H$ on the translated distribution. Every other index
uses the indicated induced form and the basis sum attached to $\gamma$.
The entire family, paired with the ordinary value on $\gamma$, must come
from a single element of `unitIntegralPairs` for these coefficients.
This is a condition on the integrals themselves.

Assume characteristic zero and separation of constants by the prescribed
root domain. `original_of_pair` includes this pair in the span and applies
`mem_span_unitIntegralPairs_iff`. The two descriptions of the families agree
on each alternative of the index. Splitting off the extra term gives the
deformation sum with its unshifted value as limit.

`descent_of_points` assumes that the generator set is exactly the range
above, that `originalPairs` holds at each point and ambient Levi, and that
the smaller centers satisfy `InducedOrbits` for every required term.
Together with the motion and unitarity these conditions give `UnitOrbits`
and hence `UnitDescent`. The last conclusion of `deformationGerms` and the
span equality give the logarithmic expansion for every geometric
$\gamma$ with constant the unshifted top form on $\gamma$. This argument
does not construct the orbital measures or verify either family of integral
hypotheses for a reductive group.
