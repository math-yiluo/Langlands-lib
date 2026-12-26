# Weight of the distinguished rational class

`LocalLieFamily.distinguished` is the rational class of the pinned
representative. It is defined by the identity transporter in the geometric
Levi. `RootInduction.local_character_distinguished` shows that the
inverse-parameter coefficient at that class is one, including after
restriction along an arbitrary homomorphism of the acting groups.

For general class representatives `LieClassPoints.invariant_origin`
computes the image of the transporter invariant in commutative
cohomology. By `StableOrbit.parametrization` the transporter chosen
for the distinguished class gives the same invariant as the identity
transporter. The latter has constant cocycle one, which maps to the
neutral class. Apply this calculation with the equivariant isomorphism
from the geometric stabilizer to the points of the centralizer torus.
Both the local duality isomorphism and evaluation by the inverse dual
point preserve one. Finally `local_character` supplies this evaluation
in any ordinary chart above the parameter.

`RootInduction.countTransfer_of_single` applies `baseCount_of_single` on
each side. Assume a single integral orbit in the distinguished class on
the original side and a single integral orbit in any one class on the
induced side, with the compact containment conditions of `SingleBaseOrbit`.
The original count is one by the character calculation, and the induced
count is one because all its coefficients are one. This proves
`CountTransfer` at exponent zero under those hypotheses. This is the
coefficient and counting argument behind the base case of Halleck-Dubé,
Lemma 16.22, p. 160, using Lemma 16.17(1). The geometric single-orbit
conditions are separate from the calculation of the coefficient.
