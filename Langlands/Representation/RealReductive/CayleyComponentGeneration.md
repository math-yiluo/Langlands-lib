# Generating normalized induction from one component constituent

`HilbertRepresentation.IsGeneratingRestriction π ρ` asks for an isometric
intertwiner from a subgroup representation `ρ` into the restriction of `π`
such that the translates of its image span the entire space of `π`. The span
is algebraic. There is no orthogonality condition on different translates.

Let `P` be a parabolic pair of a group of inner type, `σ` an irreducible
unitary representation of the zero Levi, and `τ` an irreducible constituent
of its restriction to the zero Levi of the component pair.
`IsComponentConstituent.isGeneratingRestriction` gives this property for the
normalized inductions of `σ` and `τ` at any common exponent. In particular,
the translates of the component induction suffice even when the restricted
coefficient has several constituents.

## Proof

Let $H=G^\circ$ and let $M$ be the zero Levi. Choose representatives of
$G/H$ in the compact Levi by `exists_compactLevi_section`. The resulting
quotient map on $M$ identifies $M/(M\cap H)$ with $G/H$. The isometric
embedding $j$ of the coefficient `τ` has closed, nonzero image $C$ invariant
under $M\cap H$, by `componentPair_zeroLevi`.

By `exists_eq_scalar_of_finiteIndexConjugateStarProjection` in
`FiniteIndexUnitaryGeneration`, the sum over the cosets of the conjugates
of the orthogonal projection onto $C$ equals $cI$ with $\Re c\ge 1$.
Project orthogonally onto $C$, apply the inverse of $j$ on its image, and
scale by $c^{-1}$. The resulting map $r$ intertwines the subgroup actions
because the projection commutes with the subgroup. With the representatives
$s_a$ chosen above, `exists_component_reconstruction` therefore gives

$$
\sum_a \sigma(s_a) j r \sigma(s_a^{-1})=I.
$$

Induce $j$ and $r$ on the identity component. The map from $j$ is isometric
by `InductionOrthogonalSum`. Use `componentInductionEquiv` to identify the
ambient compact picture on the component with the full induction. The
intertwining identity and the pointwise sum calculation `inclusion_sum`
of `ParabolicCosetResolution` transfer the displayed formula to the induced
maps. Each term of that finite sum takes values in a translate of the induced
image. Thus every submodule containing all these translates is the whole space.
