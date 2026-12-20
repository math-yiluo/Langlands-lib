# Lifting an atlas and exactness on Picard components

Let $X$ be a scheme over a field $k$ and $i:J\to K$ a homomorphism of
commutative group schemes on $X$. `ReductionAtlas X i` consists of a
`FamilyAtlas` for isomorphism classes of $K$-torsors, with chart locally
of finite type over $k$, a $K$-torsor representing its family, and a
$J$-torsor on the same family of schemes mapping to it along $i$.
This requires a lift on the whole chart. The module does not establish
existence of this atlas.

For smooth affine $J$ and $K$, `ReductionAtlas.trivialReductions X i`
is the subgroup of Picard components containing a torsor which extends
to the trivial $K$-torsor. Two lifts of a single $K$-torsor differ by
an element of this subgroup. Indeed, take the contracted product of one
lift with the opposite of the other and use cancellation in the target.
Applied to the trivial torsor, this also proves closure under subtraction.

Over an algebraically closed field, `ReductionAtlas.lift` lifts every
$K$-torsor by specializing the chart at a rational point. Thus
`ReductionAtlas.surjective` gives surjectivity on components.
`ReductionAtlas.ker_eq` identifies the kernel with `trivialReductions`.
For this, label each chart point by its lifted component modulo that
subgroup. The label is constant on each chart component by the family
relation, and agrees on points with isomorphic images by the difference
argument. The chain criterion `FamilyAtlas.eq_of_familyClass_eq` then
makes it constant over each target component. Every lift over the
identity component therefore has zero label.

This is a derived criterion for the passage from torsors to components
in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6, used in the
neutral calculation of *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3. Identifying the subgroup with the image from a
particular kernel group scheme requires additional exactness data.
