# Dimension of the regular affine Springer fibre

`RegularSpringerDimensionStatement` specializes Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, Proposition 3.7.5 (printed p. 47) to a split
pinned group over a field $k$ in good characteristic. It uses the adjoint
action, characteristic map and Kostant section. The geometric disc has
algebraically closed coefficient field $K$ over $k$. The integral parameter
$a$ is required to be regular semisimple on the punctured disc.

The comparison `c` supplies the regular centralizer and hence its local
Picard functor $P$. The theorem asserts finiteness of the cameral algebra
over $K[[t]]$ and the existence of presentations by finite type stages of
both $P$ and the regular affine Springer fibre $M^{\mathrm{reg}}$. On any
presentations their dimensions, measured by the supremum of the Krull
dimensions of the stages, satisfy
$$
  \dim P=\dim M^{\mathrm{reg}}=\delta,\qquad 2\delta+c=d.
$$
Here $\delta$ is `lieDefectDimension` of `discArc p a`. A cameral lift
exists, and for each lift the Weyl orbit is free and $c$ is its
`cameralConductor`. The integer $d$ is the order of the discriminant.
This version of the formula uses natural numbers throughout.

The regular inclusion also gives $\delta\le\dim M$ for every presentation
of the full affine Springer fibre. An upper bound for $\dim M$ requires
further information about the nonregular locus, as in Proposition 3.7.1.
