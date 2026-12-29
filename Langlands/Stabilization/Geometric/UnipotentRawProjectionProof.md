# Evaluation of the projected raw invariant on unipotent classes

`unipotentRawProjection` proves `UnipotentRawProjectionStatement`. It uses
`unipotentIntegralProjection` to show that every rational representative
of a unipotent label meets the levels and that any expansion has at most
one row. Such a row is present exactly in the elliptic case.

## The criterion at one label

Fix $e$ unipotent. For any representative $p$ and measure $m$ realizing
a ratio $r$, choose the raw scalar $a(p,m)$. This row alone gives a full
expansion by `singleRow`. Indeed, any representative of the same label
has the same unipotent factor class by `unipotentClass`, and hence the two
pairs are simultaneously equivalent by `unipotentCentralProjection`.
The central unit stabilizer has order one, so `rowMass` reduces this row
to $a(p,m)r$. Applying projection to this choice gives the claimed scalar
formula for **every** such measure. Applying it to an expansion provided
by the finiteness clause gives a measured representative in the elliptic
case and the empty sum in the nonelliptic case.

Conversely, use the postulated representative when $e$ is elliptic. In
the other case `emptyRows` covers all representatives because any one
would make $e$ elliptic. The support factorization follows by taking the
raw scalar itself as residual factor. Both the invariant weight and the
rational stabilizer order equal one. In an arbitrary realized expansion
the one possible summand has the required value by the scalar formula,
and the empty sum agrees by the vanishing condition. This proves
`projection_iff`.

## A complete family of measured lifts

Each elliptic unipotent label has a rational representative by
`unipotentLabelEquivalence`, so it is admissible by `unipotentClass`.
A nonelliptic unipotent label has no rational representative, since by
`unipotentClass` any one would make it elliptic. There the criterion
reduces to $C.a_{\mathrm{ell}}(e)=0$, which follows from the support
clause of `C.EllipticInputs`: a nonzero elliptic coefficient occurs only
at an elliptic index. Thus projection holds on the entire range.

The bijection with rational factor classes makes the labels of the lifts
distinct. At the label of $x$, `coord_sum` leaves only $b(x)$ times the
nonzero ratio of that lift. Cancelling the ratio against the scalar
formula determines $b(x)$. Conversely, for each elliptic unipotent label,
choose a rational representative and use surjectivity to find its lift.
The same one-term evaluation gives the projection there. At a nonelliptic
label all coordinates and the elliptic coefficient vanish.
