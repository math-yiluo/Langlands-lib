# Exactness of the connected Aubert functor

`RationalAubertExactStatement` gives the finite-length form of AGIKMS
v3, Theorem B.2.3(1), pp. 158–159. Its input is a connected reductive
group over a nonarchimedean local field with a maximal split torus,
a generic cocharacter and an order on the simple relative roots.
Smooth representations of the rational point group are complex, with
carrier universe `max (u+1) v` for a field in universe `u`.

The statement concerns the specific covariant endofunctor
`rationalAubertFunctor` and its restriction `rationalAubertAction` to the
full subcategory of representations of finite length over the group
algebra. The restriction is additive, complex linear, faithful and exact.
Exactness means preservation of short exact sequences of intertwining
maps, tested on the underlying linear maps. The statement includes that
preservation property for the ambient functor on finite-length inputs.

The ambient functor carries irreducibles to irreducibles, as in Theorem
B.2.3(3). On every rank category it is naturally isomorphic to the
terminal quotient in removed-root degree $r-t$ of Definition B.2.2.
On each support category it is naturally isomorphic to the canonical
rational sharp functor. The comparisons are stated on the full smooth
categories. Complex linearity and faithfulness are additional properties
of this realization, with faithfulness derived from exactness and
preservation of irreducibles on the finite-length category.
