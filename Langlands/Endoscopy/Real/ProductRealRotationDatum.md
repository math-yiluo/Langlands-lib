# The Galois conjugacy datum for elliptic rotations

This module specializes [the rational conjugacy formalism](../TwistedConjugacy.md) to ordinary conjugation of special orthogonal isometries in a real plane chart.

## Real structure

`RotationDatum.SO` consists of determinant-one isometries over $\mathbb C$ for the complexification of the given real form. The nonidentity element of $\operatorname{Gal}(\mathbb C/\mathbb R)$ acts by $g\mapsto(v\mapsto\overline{g\bar v})$. The [real-structure calculation](ProductRealFullOrbit.md) shows that this preserves determinant one. Applying it twice gives the identity. `fixed_iff` identifies the fixed subgroup by the existence of a real isometry extended by $g$.

`datum` uses ordinary right conjugation with the rotation in the reference chart as base. The base has determinant one and extends a real rotation. Membership in the centralizer is equivalent to commuting with this rotation in the full orthogonal group.

## Centralizer coordinates

When the reference rotation is [strongly regular](ProductRealStrongRotation.md), the rotation homomorphism bijects the complex points of the compact torus with the point centralizer. `chart_conjugation` shows that this chart intertwines the inherited action with $u\mapsto\bar u^{-1}$. The [Galois comparison](RealEllipticGalois.md) therefore gives `cohomology`, the equivalence from ordinary torus cohomology to the first Galois cohomology of the centralizer.

## Transporter direction

For a transporter $x$, right conjugation sends the base $R$ to $x^{-1}Rx$. Put $g=x^{-1}$. At conjugation $\tau$, the boundary $x\tau(x)^{-1}$ equals $g^{-1}\tau(g)$. `boundary_iff` proves that its equality to the rotation by $b$ is precisely the [chart cocycle equation](ProductRealRotationInvariant.md) for $g$ and $b$, by evaluating on conjugate vectors. This last calculation holds without regularity.
