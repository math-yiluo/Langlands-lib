# Specialization of the Harris CM Galois action at a torsion stage

The special-fibre calculation in §5 of Kottwitz's *On the λ-adic
representations associated to some simple Shimura varieties* (Invent. Math. 108,
1992, p. 661) starts by comparing cohomology across good reduction. The
comparison here applies to a Harris CM level with a smooth proper model at a
finite place, a finite locally constant sheaf on the model, and an isomorphism
from its restriction to the specified Harris torsion coefficient sheaf. A
natural number outside the place ideal annihilates the extended sheaf.

`cmHarrisLevelSpecializationIso` pastes the Harris geometric generic pullback
square with the generic-fibre square of the supplied model. It uses the
inverse-image composition isomorphism and the given coefficient isomorphism
to identify the actual geometric coefficient sheaf with pullback from the
model. It then applies `placeGeometricSpecializationIso` to obtain the
cohomology isomorphism to the geometric special fibre.

`cmHarrisLevelSpecializationIso_equivariant` intertwines the actual Harris
cohomology action of the global restriction of a local Galois element with
pullback by its residue action. The Harris operator is expressed as pullback
with its specified coefficient comparison. Pasting inverse images and applying
naturality in the coefficient isomorphism give the commuting coefficient
square. Naturality of cohomology pullback gives the corresponding commuting
square on cohomology, which composes with the equivariance of
`placeGeometricSpecializationIso`.
