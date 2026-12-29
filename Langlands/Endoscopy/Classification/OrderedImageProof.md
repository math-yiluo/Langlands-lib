# Recovering the span of matched pure tensors

`orderedImage` proves the [orbital matrix criterion](OrderedImage.md)
`OrderedImageStatement` for every choice of ordered cuts. It identifies
`GridSpan` with `PureImage` by linear algebra. The regular index set $I$
may be infinite. All spans are algebraic.

For connected tests on the two factors, let $P$ and $N$ give their
respective functions of orbital values on $I$. Write $u\boxtimes v$ for
the matrix with entries $u(i)v(j)$. By `Distribution.tensor_apply_tensor`,
$$
  \operatorname{grid}(f\otimes h)=Pf\boxtimes Nh.
$$
By [ordered matching](OrderedLevi.md), a product test has a supported
source match exactly when the diagonal of its grid is `Attained`.
The proof uses the off-diagonal entries to recover a decomposition of
the test itself.

## Row and column spans

Suppose $M$ is a finite linear combination of outer products. Choose
linear projections $A,B$ onto its column and row spans by extending the
identity maps on those spans. Applying $B$ to every row, then $A$ to
every resulting column, fixes $M$ and carries $u\boxtimes v$ to
$Au\boxtimes Bv$. Two applications of span induction show that every
such projected product lies in any subspace containing the products of
columns of $M$ with rows of $M$. Thus $M$ belongs to that subspace as
well (`rows_cols`).

For `Exchange`, put $a_i=c_i M(-,e(i))$ and $b_i=M(i,-)$. The symmetry
$c_j M(i,e(j))=c_i M(j,e(i))$ implies that the weighted transpose
$$
  (TQ)(x,y)=c_{e^{-1}(y)}^{-1}c_x Q(e^{-1}(y),e(x))
$$
fixes $M$ and sends $a_i\boxtimes b_j$ to $a_j\boxtimes b_i$.
Write $D_{ij}=(a_i+a_j)\boxtimes(b_i+b_j)$. Polarization gives
$$
  (1+T)(a_i\boxtimes b_j)=D_{ij}-\tfrac14(D_{ii}+D_{jj}).
$$
If a subspace contains all $D_{ij}$, its inverse image under $1+T$
contains every product of a column of $M$ with a row of $M$, since $e$
is surjective and the $c_i$ are units. By `rows_cols` this inverse image
contains $M$. Dividing $(1+T)M$ by two gives $M$ in the original subspace.

## From grids to tests

For $k$ in [the span of connected products](OrderedLifting.md), `slices`
uses span induction and the tensor formula to show that its grid is a
finite sum of outer products, with columns in the range of $P$ and rows
in the range of $N$.

Choose linear sections $A,B$ of $P,N$ on their ranges and extend them
linearly to all functions on $I$, with values still in the connected
test spaces. Applying $B$ to rows and $A$ to columns, taking function
values at each step, defines a linear recovery map $R$ on all grids.
Its codomain consists of functions of the two group variables. On
$u\boxtimes v$ it gives the function of $Au\otimes Bv$. For $u,v$ in
the respective ranges, this tensor has grid $u\boxtimes v$. When its
diagonal is attained, the tensor is matched. Transport along the packet
key equalities in `Side.atKey` writes its connected factors as tests
for the chosen embedding.

Take the inverse image under $R$ of the span of functions of matched
single tensors. For a rectangular grid, every column times row product
belongs to this inverse image because its diagonal is attained. For an
exchange grid, the same holds for each $D_{ij}$. The preceding arguments
put the whole grid in the inverse image in either case. Hence `GridSpan`
puts the recovered function of every matched $k$ in `connectedProducts`
in the span of functions of matched single tensors.

For each connected pure test, the difference from recovery is
$$
 f\otimes h - APf\otimes BNh
    = (f-APf)\otimes h + APf\otimes(h-BNh).
$$
Both terms match the zero source test since one factor has all orbital
values zero in each. By linearity the difference belongs to the same
span for every $k$ in `connectedProducts`. Adding back the recovered
function and using extensionality of Schwartz–Bruhat tests gives
`PureImage`.

## From tests to grids

For a matched single tensor the grid $M$ is an outer product, so
$$
  M(\delta,j) M(i,\delta)=M(i,j) M(\delta,\delta).
$$
Scaling its supported source match by $M(i,j)$ preserves the support
condition and attains the left side as a function of $\delta$. Thus $M$
is rectangular. Applying the linear grid map to the span in `PureImage`
gives `GridSpan`.
