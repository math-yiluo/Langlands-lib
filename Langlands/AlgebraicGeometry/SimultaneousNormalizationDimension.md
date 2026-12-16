# Finite exceptional sets for maps of curves

The lemmas in `Langlands.AlgebraicGeometry.SimultaneousNormalization` give
the dimension argument for the finiteness clause of
`SimultaneousNormalizationFibersStatement`. They are derived from the
component formula for local dimension and the topology of Noetherian
schemes. Throughout, a curve has dimension one as a whole and may have
isolated points.

## Complements of dense opens

`closed_compl` and `finite_compl` show that the complement of a dense
open in a Noetherian curve is a finite set of closed points. The proof
works with dimension at most one. Every irreducible component contains
a nonempty open of the ambient Noetherian space and therefore meets the
dense open. Its complement thus contains no component. The dimension
bound forces all points in that closed complement to be closed by
`Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset`.
The complement is then discrete by
`Stacks.AlgebraicGeometry.BirationalCurveFinite.isDiscrete_of_forall_isClosed_singleton`.
It is compact, hence finite.

## Dimension and finite fibres

Let $X$ be of finite type over a field. For a dense open $V$ of $X$,
`dimension_le_of_dense_open` proves $\dim X\leq\dim V$. Indeed, the
dimension of $X$ is the supremum of the local topological dimensions.
For any point choose an irreducible component through it attaining its
local dimension. At a point of this component in $V$, the component
formula `topologicalKrullDimAt_eq_iSup_irreducibleComponents` bounds its
dimension by the local dimension there. Since $V$ is an open neighbourhood,
that local dimension is at most $\dim V$.

For a morphism $f:X\to Y$ to a curve and an open $U$ of $Y$ over which
$f$ is an isomorphism, `finite_preimage` assumes that $V=f^{-1}(U)$ is
dense in $X$. It concludes that every set-theoretic fibre is finite.
Over $U$ this follows from injectivity of the isomorphism. Elsewhere the
fibre lies in the complement of $V$, which is finite by the first argument
because $\dim X\leq\dim V=\dim U\leq\dim Y=1$. These steps use neither
normality of $X$ nor a common field of definition for the morphism.
