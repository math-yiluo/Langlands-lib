# Rational classes of a local Lie family in the ambient group

This module relates the class and measure constructions of
`Weighted.LocalLieFamily` to `LieTrace.OrdinaryRows` in characteristic
zero. It uses the actual groups and the two integral models of a local
unweighted diagram.

## Representatives under a Levi inclusion

For a local Lie family $U$ and a regular parameter $b$,
`LocalLieFamily.ambientBase` is the image of $U.y(b)$ in the ambient Lie
algebra. `ambientPoint` uses the rational class transporters of the local
family and the same inclusion.

`ambient_representatives` assumes the ambient base point is regular with
full torus centralizer. The first parabolic chart exhibits the embedding
as a rational Levi, so `leviCentralizerCharacterization` presents it as the
centralizer of a split torus. The representatives in the Levi itself are
provided by `FullLevi.representatives_point` using the separable closure.
By `leviLieClasses` their images meet each rational orbit of the ambient
stable class exactly once. The ambient points agree with these images by
the formula for the identity inclusion and `GeometricLie.point_eq`.
An isomorphism from the separable closure to the chosen algebraic closure
transports conjugacy in both directions by `FullLevi.lieConjugateOver_map`.
This works for any of the local Levi inclusions with ambient regularity.

`matchesClasses_of_stable` takes a locus equal to that stable class, a
common compact mass, and the coefficient comparison on rational orbits.
Regularity at the ambient base point follows from `CompactMassOn`.
Finiteness of the local class index gives an ordinary transversal. Applying
`CompactMassOn.matchesClasses` to the actual model, vertices and measures
of the family then gives the comparison for every transversal.

## One parameter for both sides

`OrdinaryClassParameters` asks for a common regular parameter at each
ordinary row $y$. Its endoscopic base point is stably conjugate to $y$.
The image fibre for every stable conjugate of $y$ equals the stable class
of the ambient base point. Finally, on each rational ambient orbit the
character of the local data agrees with the ordinary factor at $y$.
These are geometric and coefficient hypotheses.

`ordinaryRows_of_classParameters` assumes these hypotheses, good local
data, the two hyperspecial unit tests and ambient Haar normalizations,
and corresponding measures for matching pairs. Both stable classes are
nonempty since they contain their base points. Every pair between them
matches by the fibre hypothesis. Hence `common_compactMassOn` supplies a
single positive compact mass. Applying `matchesClasses_of_stable` twice,
with constant coefficient one on the endoscopic side, proves `OrdinaryRows`
with that same scale on each side. The result concerns the groups and
models in the given local data. It does not construct those data from a
prescribed ordinary endoscopic datum.
