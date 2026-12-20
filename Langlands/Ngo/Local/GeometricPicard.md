# Geometric local Picard groups of the regular centralizer

`GeometricPicardStatement` is a geometric formulation of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.9, pp. 49–53. The coefficient field $K$ is algebraically closed. Fix a split pinning, the adjoint action, the characteristic map and the Kostant section, under `GoodCharacteristic` as in the local theory. Take a disc parameter which is regular semisimple on the punctured disc. Regular semisimplicity of its reduction is unnecessary.

The regular centralizer is smooth and commutative. Its pullback along the arc of the parameter is identified by equality with `localCentralizer`, and its Picard functor of framed twists by equality with `localPicard`. The comparison with the cameral root functor is normalized by `Cameral.IsComparison`. The generic cameral lifts exist and form a free transitive Weyl orbit. For each lift $x$ the statement uses its monodromy $\pi$ and the associated branch of the normalization.

## Reading the component calculation

`CameralDualResult` includes `NormalizedPicardDuals`, which gives the finite type Néron model obtained from the normalized cover, its greatest bounded points, and a discrete geometric Grassmannian. Inside that assertion `HasPicardDualSequence` describes the sequence for the relative identity component $J^0$ of the local regular centralizer $J$.

* On geometric points the map $P(J^0)\to P(J)$ is a quotient map and a surjection. Reduction identifies its finite kernel with the rational component quotient of the special fibre of $J$. The induced sequence on components is exact at the middle term and surjective at the last term.
* `RealizesNeutralQuotient` identifies the component group of $P(J^0)$ with the geometric Picard group for the neutral part of the normalized model. The kernel of this quotient is open and irreducible and equals the identity component. Equivalently one divides generic loops by the integral subgroup of that neutral part. The isomorphism with the full integral cocharacter coinvariants is unique with the given loop formula.
* The image of the boundary agrees with the image of the centre map into the coinvariants. The second component group is the image of the map to the auxiliary coinvariants. `RealizesPicardDual` gives the closed diagonalizable subgroups over arbitrary coefficient rings by their universal properties. The first is the fixed subgroup of the dual torus and the second is the kernel of restriction to the centre components. The complex character test uses the Weyl group of the connected dual centralizer.

The final containment in Proposition 3.9.2 on p. 50 prints the first component group in place of the inertia image. We use $\pi(I)\subset W(\widehat H)$ as in the argument on p. 53. The first component group need not even be finite, as the split torus example shows.

## Naturality and arithmetic

`HasArcMonodromy` starts with actions on the geometric closure and on the coefficient field, and a datum twist trivial on inertia. For an equivariant arc it determines the action on the datum at the lift, including the restriction to inertia and the conjugation law under change of point. Its local constancy conclusion assumes local constancy of the twist and the orbits of the evaluated linear forms.

`HasPicardTransport` applies to the presentations and cameral pair in the sequence. It gives Weyl transport and the action of a compatible arithmetic lift on loops, both component groups and the centre image. With density of powers modulo inertia and locally constant cocharacter orbits it gives the unique actions through the quotient by inertia and the corresponding character tests. These are the compatibility statements used with the geometric calculation in §§4.15 and 8.2. The formulation allows arithmetic groups and character targets in separate universes.
