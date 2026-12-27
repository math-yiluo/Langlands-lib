# Extracting the induction identity from character tests

Arthur, *A stable trace formula I*, §5, pp. 77–79, gives the
character expansion (5.6), explains products over the places and
discusses compatibility with induction. The induced sets of §7,
pp. 98–99, enter the proper terms of Proposition 10.7, §10,
pp. 144–146. This module derives a pointwise consequence of a
character matching hypothesis on a selected set of tests.

## From matching to a single column

Fix a stable inducing label $i$ for a proper Levi $M$ and a twist
$\xi$. Write $\phi$ for its induced stable element and $C_j$ for the
multiset of constituents induced from $j$ at the same twist.
`OrbitMeasure.Transfer.Matching` assumes finite support for the two
rows $D(\phi,\cdot)$ and $D_M(i,\cdot)$ and the equality
$$
  \sum_y D(\phi,y)f(y)
   =\sum_j D_M(i,j)\sum_{y\in C_j} f(y)
$$
for each selected $f$. Multiplicities enter the inner sum.

To extract the column at $\pi$, suppose one can find a selected
function nonzero at $\pi$ and vanishing on any prescribed finite set
away from $\pi$. Take that finite set to contain the target row
support and all multisets over the source row support. The left side
reduces to $D(\phi,\pi)f(\pi)$. Each relevant multiset sum is its
count of $\pi$ times $f(\pi)$, by induction on the multiset.
After cancellation the counts can be expanded as sums over their
individual copies. This proves `Matching.induces`, including at
reducible parameters. Finiteness here is a hypothesis on each row,
with no uniform bound.

## Separation by projected products

For the ambient level of a `UnitaryExpansion`, `products` consists
of transforms of the projected convolutions $(k_i*b)*k_i^*$ of
`LevelCorners`, using the level measures and central character.
If $\pi(k_i)$ is nonzero, its finite-dimensional range has positive
dimension. Surjectivity of the compressed action gives a nonzero
trace at $\pi$. Joint interpolation preserves this action and imposes
the zero operator at the other finitely many classes. The compressed
trace equals the ordinary transform, and `LevelKernel.same` realizes
the same transform by a projected product.

`column_of_products` uses `KernelAlgebra.detects` to obtain this
separation at every class and `ConstituentTransfer` to commute the
column with the proper induction sum. It assumes level kernels, the
pointwise algebra condition, matching on the products and absolute
summability at the specified column. In particular it does not
construct the spectral transfer factors or establish matching for
the endoscopic groups.
