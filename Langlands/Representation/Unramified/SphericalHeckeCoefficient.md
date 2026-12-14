# Spherical coefficients detected by intertwining maps

For a smooth local representation $\rho$, a spherical vector $x$ and a complex linear functional $L$, `sphericalHeckeCoefficient` is $g\mapsto L(\rho(g)x)$. No topology on the vector space or continuity of the functional is required.

Suppose that intertwining maps from $\rho$ to an irreducible admissible object $A$ separate the vectors of $\rho$, and that $A$ has spherical Hecke spectrum $s$. `integratedAction_eq_of_separating` transfers the action of the whole spherical algebra to $x$. Indeed, `exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum` gives scalar action on the fixed space of $A$ and `IsSatakeCharacter.unique` identifies the scalar with the prescribed character. Each intertwiner sends $x$ to a spherical vector and commutes with the integrated action. Thus every intertwiner kills the difference between the action on $x$ and the predicted scalar multiple.

`isSphericalHeckeEigenfunction_of_separating` applies this result to the functionals $L\circ\rho(g)$ for arbitrary $g$. Local constancy of the orbit map gives continuity, and `integratedAction_dual` gives the scalar integral formula. Right invariance follows directly from the fixed vector property.
