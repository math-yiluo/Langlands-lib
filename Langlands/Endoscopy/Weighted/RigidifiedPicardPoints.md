# From geometric points of the rigidified Picard group to torsor components

Let $k$ be a field and $\Omega$ its algebraic closure. Fix a field-valued parameter over the base of a Hitchin family, with a section of the curve and a smooth commutative group scheme on the parameter space over the curve. Suppose the marking group is geometrically connected. For a [smooth rigidified representation](../../Ngo/Hitchin/RigidifiedRepresentation.md) $R$, let $G$ be its representing group over $k$, $Y$ the geometric test curve and $H$ the specialized group on $Y$.

With the additional assumption of affineness of the original group over the parameter space, `PicardFibre.picardCoordinate` is a surjective group homomorphism
$$
G(\Omega)\longrightarrow \operatorname{picardComponents}(Y,H)
$$
with kernel the image of $G^\circ(\Omega)$. The target consists of classes of torsors for $H$ modulo connected families, with addition given by contracted product. For a geometric point represented by a framed torsor, the map takes the class of the underlying torsor. This supplies the component map for the full rigidified group. A degree condition can then be imposed on the target.

## Comparison of the two fibres

The [geometric point quotient](../../GroupScheme/FiniteFieldTorsorPoint/PointComponents.md) identifies points modulo the neutral subgroup with connected components of the base change to $\Omega$. The [comparison for rigidifications](../../Ngo/Hitchin/RigidifiedComponents.md) uses a pullback with the field and the representing group in the opposite order. Pullback symmetry gives a homeomorphism and thus a bijection on components. In `swapComponents_point` the two pullback projections show that this bijection takes a geometric point to the component of the corresponding classifying section. Composing the two comparisons gives `forget_frame`, an equivalence of sets with the specified evaluation formula.

## Multiplication and coefficient change

Lift any two components to geometric points, then represent each by a framed torsor using surjectivity of the classifying map. The product axiom for $R$ gives a contracted product whose framed class represents the product point. The [contracted product formula](../../Ngo/Hitchin/PicardProduct.md) identifies its underlying class with the sum of the original two classes. This proves `forget_frame_mul`. Composition with the quotient projection gives `picardCoordinate` and its surjectivity and kernel statements.

For $g\in\operatorname{Gal}(\Omega/k)$, the point with coefficients conjugated by $g$ is classified by pullback of the framed torsor along the corresponding spectrum morphism `coefficientTest g`. This follows from naturality of the representing isomorphism and gives `picardCoordinate_conjugate`. In particular this formula is available for geometric Frobenius over a finite field.
