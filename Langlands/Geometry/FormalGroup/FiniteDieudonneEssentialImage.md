# Essential image of primitive covectors

Assume `PrimitiveAffinePointReconstructionStatement` over the perfect
base field. Then every finite Dieudonné module is isomorphic, compatibly
with both operators, to the primitive covectors of a finite commutative
group scheme of $p$-power exponent.

For a module $M$ use the group scheme `pointScheme` and the bialgebra
identification `pointCoordinates` of `FiniteDieudonnePointScheme`.
The primitive universal covectors transported across this identification
form the intertwiner `universalHom` from $M$ to the module of the group
scheme. Evaluating this intertwiner at an algebra point gives precisely
the point of $M$ classified by the corresponding map on the point ring.

By affine point reconstruction, evaluation is bijective on the group
scheme side. On the module side the same holds by `pointEquiv`. Hence
precomposing by `universalHom` is bijective on points over any test
algebra. Specializing to the Cartier series algebra, the two detection
lemmas in `FiniteDieudonnePoints` show that the intertwiner itself is
bijective. Its inverse gives the isomorphism in the orientation used
by `FiniteDieudonneRealization.essentiallySurjective`.
