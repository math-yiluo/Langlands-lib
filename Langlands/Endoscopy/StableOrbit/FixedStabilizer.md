# Stabilizers on coefficient points and on fixed points

Let $G$ act on a separated $k$-scheme $Z$ and let $x\in Z(k)$. Let $J$ be a group scheme equipped with an isomorphism to the stabilizer fibre at $x$. This is the situation of the regular centralizer at a rational section in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.4.3–4, 1.5.1 and 1.6.2. The constructions here apply to any such action.

For an extension $L/k$, `actionOnSections` is the $G(L)$-action on $Z(L)$ given by the scheme action. The Galois action `galoisOnSections` is precomposition by the test morphism induced by a coefficient automorphism. Naturality gives the compatibility of the actions, and `fixedSection` gives the fixed point $x_L$.

The map `coefficientStabilizerEquiv` identifies $J(L)$ with the stabilizer of $x_L$ in $G(L)$. Evaluate the represented subgroup on $\operatorname{Spec} L$ and use the point comparison for the pullback along the identity to identify the image. The resulting map is postcomposition with the stabilizer inclusion and the identity pullback projection. Thus it commutes with Galois conjugation. If $J$ is commutative, `commute_isotropy` gives commutativity of the full stabilizer over $L$.

Now suppose $G$ and $J$ are affine, $L/k$ is Galois and the field inclusion induces the topology on $k$. With $\Gamma=\operatorname{Gal}(L/k)$, `fixedStabilizerHomeomorph` is a multiplicative homeomorphism

$$J(k)\simeq \operatorname{Stab}_{G(L)^\Gamma}(x_L).$$

Use `fibreStabilizerHomeomorph` over $k$ and identify the ambient group via `rationalFixedHomeomorph`. A base point of $G$ fixes $x$ exactly when its extension fixes $x_L$, since the test map from $\operatorname{Spec} L$ to $\operatorname{Spec} k$ is an epimorphism. Restrict the ambient homeomorphism to these subgroups. `coefficientStabilizerEquiv_extend` checks that the resulting map into $G(L)$ agrees with extension followed by the geometric stabilizer identification. When $L$ is a Hausdorff topological ring, `isClosed_coefficient_stabilizer` also gives closedness in $G(L)$ by the pullback point comparison over $L$.
