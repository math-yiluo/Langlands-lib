# Proof of identity transfer on a torus

`Langlands.Endoscopy.Transfer.IdentityTorus.identityTorus` proves `IdentityTorusStatement`.

For a commutative group the full stabilizer is the whole group, so any two coset representatives give the same quotient point. For the trivial character the descended function is constant with value $f(p)$, and integration against a probability measure returns that value. A character trivial on this full stabilizer would be trivial everywhere. Thus `weightedOrbit` uses its zero branch for every nontrivial character.

In the rational chart the group remains commutative over the algebraic closure. Conjugation is trivial there, and injectivity of scalar extension gives `geom`, the equality criterion for geometric conjugacy. The stable transversal contains the point by coverage and contains no other point by stability. The identity projection and norm relation similarly identify the source locus with the singleton. `source_exists` constructs its transversal, and `source_single` handles arbitrary choices.

The source integral uses `evaluate` with the trivial character. For the auxiliary integral, lift the acting point through the surjective projection. The action then reduces to ordinary conjugation, so the integrand again has constant value. Mass one and the singleton stable sum give evaluation. The diagonal normalization of the raw factor now reduces the matching condition to pointwise equality in both directions, using regularity and strong regularity at every point.

Finally the image of the central kernel is trivial because the projection is the identity. With trivial character the source function therefore satisfies the auxiliary transformation rule. Its compact topological support supplies the required compact set downstairs. This constructs a matching auxiliary test, and equality of the underlying functions gives uniqueness.
