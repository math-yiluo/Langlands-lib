# Frobenius twists of the degree-zero Picard group

Let $k$ be finite and fix a parameter and a marking over $k$. Write $Y$ for the test curve over $\bar k$ and $H$ for the induced commutative group on it. Let $G$ be the group of a `RigidifiedRepresentation` $R$. We use smoothness and affineness of the original group and geometric connectedness of the marking group in the comparison that forgets the frame.

For a datum action $m$ let $A$ be its cocharacter coinvariants and $p\colon D.Y\to A$ the projection. `ComponentCoordinates` is an input isomorphism
\[
 e\colon \operatorname{picardComponents}(Y,H)\simeq A.
\]
Here the source is defined using families of unframed torsors. Composing the comparison `forget_frame_mul` of `RigidifiedPicardPoints` with $e$ gives `componentEquiv` from $\pi_0(G_{\bar k})$ to $A$ in multiplicative notation. On a geometric point the formula is $e$ applied to its unframed Picard class.

## A criterion on generators

`StableGenerators` asks for a set spanning $D.Y$ over $\mathbb Z$. For each member $y$ there must be a framed torsor with class mapping to $p(y)$ such that its geometric Frobenius pullback is isomorphic to it after forgetting the frame. No compatibility of this isomorphism with the frames is required.

`projection_fixed` deduces that geometric Frobenius acts trivially on components. The action on the component quotient comes from `pointComponents`. Apply `picardCoordinate_conjugate` to the point represented by each of the specified torsors. Invariance of the unframed Picard class under isomorphism shows that the component of this point is fixed. Under the inverse of `componentEquiv` composed with $p$, the image of every lattice element is then fixed by induction on the integral span. Surjectivity gives the assertion on the entire quotient.

## The subgroup and its twists

Write $d$ for the integral degree map on $A$, given by pairing with the invariant characters, and $n$ for the order of $\ker d$. The group `degreePicard` is the inverse image of $G^\circ$ under the $n$th power on $G$. The result `quasiCompact` follows from the component isomorphism alone by `degreeGroup_quasiCompact` in `FiniteDegreeGroup`.

With `StableGenerators`, `presentation` uses `projection_fixed` to supply the identity datum automorphism in the degree presentation of this subgroup. Its cocharacter differences vanish. Thus the twist computation of `DegreeZeroTwists` gives `twistIndex`, an isomorphism
\[
 G_{\mathrm{deg}=0}(\bar k) / \{z\sigma(z)^{-1}\}\simeq \ker d
\]
for geometric Frobenius $\sigma$. By `twistIndex_apply` the underlying value in $A$ is obtained by including the representative in $G$ and applying the unframed class formula above. If the cocharacter relations of $m$ agree with the equations of an `EllipticRelations` datum $E$, `card_twists` identifies the order of the quotient with `E.order` by the cardinality theorem for the presentation. The component isomorphism and the representatives of the generators are geometric inputs to this argument.
