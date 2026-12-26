# The transverse root homomorphism from integral diagonalization

For a local Levi $M\hookrightarrow G$ and a rational Lie vector $z$ of $G$, `LocalLevi.IntegralToralConjugate` asks for a toral tangent with the given coordinates $Z$ over the separable closure, and a point of the geometric Levi taking that tangent to the extension of $z$. Its image in $G$ must preserve the geometric Lie lattice. For a local Lie family `IntegralToralConjugates` imposes this condition for every rational class and every rational Levi translate of the corresponding point that lies in the lattice.

Suppose the local Levi is integral, the Levi roots have value of order zero, and $Z$ is transverse at $i$ with the value of that root coming from the base field. For two charts with positive and negative values respectively at $i$, `IntegralToralConjugate.geometricRoot` constructs a `GeometricRoot` at $z$. Choose the root of the original ambient pinning corresponding to $i$. The reflection of this root and the Weyl group order hypothesis give $2\ne 0$. Choose an integral lift from a simple root and conjugate its binary homomorphism by the given Levi point. `GeometricBinaryTransport` supplies the linked vectors, signed inverse actions and preservation of the lattice at integral arguments. `BinaryChartRadicals` places the two subgroups in the indicated radicals, and `BinaryCorootDiagonal` gives the restriction to the diagonal. Transversality supplies order one for the scalar in the two actions.

Such signed charts exist for every root outside the Levi. Negate the invariant direction of chart zero, realize it by a cocharacter and take a chart for its parabolic. Both charts have the same vanishing roots. The nonnegative-root test for parabolic inclusion in both directions shows that the second chart has the opposite sign at the specified root.

In relative dimension one `LocalLieFamily.value_of_integralToralConjugates` proves, for any class coefficient function, that the full local value is

$$
\left\|\operatorname{pr}_{\mathrm{fixedFlat}}(\alpha_i^\vee)\right\|
(1-q^{-1})\,\mathrm{mass},
$$

where $q$ is the residue cardinality and the projection uses the given invariant frame. At every integral Levi translate the geometric stabilizer lies in the chart Levi, so the geometric homomorphism descends by `GeometricRoot.exists_rootHom`. Its transverse action gives radical representatives by `RootHom.representatives`. The transverse discriminant ratio is $q$, so `value_of_representatives` gives the displayed formula. This argument assumes the integral toral conjugations.
