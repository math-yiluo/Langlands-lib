# A linear realization with affine homogeneous quotient

For a reductive group $G$ over $K[[t]]$, `Loop.reductiveQuotient` constructs
a closed subgroup embedding into some $\mathrm{GL}_r$ over $K[[t]]$ and
a `HomogeneousQuotient` with affine structure map.

By `Loop.reductiveConstant` it suffices to construct the embedding and
quotient over the field $K$. For the reductive group over $K$, take a
faithful closed linear representation using `affineLinearEmbeddingStatement`.
The general linear group is smooth and affine. The smooth subgroup quotient
existence theorem produces a scheme quotient with smooth surjective
quasi-compact projection and the right-coset fibre condition on all tests.
Over an algebraic closure the subgroup is connected reductive and hence
geometrically reductive by the Library's independent Haboush theorem.
The affineness theorem for homogeneous quotients of geometrically reductive
subgroups applies there. Affineness descends along the field extension.

Pull back the representation and quotient along $K\to K[[t]]$. Transport
them along the constancy isomorphism and the base change isomorphism of
the general linear group. The new projection is the old one precomposed
with the inverse target isomorphism. The fibre condition follows by
transporting the range subgroup and the expression $g^{-1}h$ through the
isomorphisms. This construction uses the field and base change results
in the Library throughout.
