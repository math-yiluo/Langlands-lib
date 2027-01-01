# From based lifts to a common transfer factor

`Datum.orderedPinning` proves [OrderedPinningStatement](OrderedPinning.md).
Write $r_n$ and $r_m$ for the reduced Levi and ambient factors. The proof
uses the graph of the full relation $R$ so that one scalar aligns the two
factors even at matches in different rows. It assumes `Datum.Pinned`,
including the common lifts and the adjointness of the maps of complexes.

## Two projections of the common data

In `Comparison.boundary`, apply the equivariant homomorphism between
based groups to both normalizer words and the old transporter. Before the
shift, the resulting normalizer ratio is the image of $f_0(x_\sigma)$ in
the receiving group. With shift $u$, [normalizerRatio_boundary](../Weighted/PinnedNormalizers.md)
and the action formula for the first word give
$$
y_\sigma=f_0(x_\sigma)\,(u^{-1}\sigma_{C'}u)
$$
by injectivity of the receiving torus coordinates. The supplied point
equation $y_2=f_1(x_2)\,d'u$ gives the other coordinate. Together these
say $y=f_*x\,\partial u$. `Projection.restriction` applies this calculation
forward on the geometric side and backward on the Weil side. Together
with adjointness this gives `PairingRestriction` for each projection.

At each graph point `Roots.common` takes the ambient terms indexed by
zero-weight orbits, using `RootLine.zeroProduct`. On the Levi side,
`SameRoot.transport` compares the type flags and dual norms via the
common root. Injectivity of the embedding into the splitting field
identifies the norms and the $a$-data after transport. Equal units under
the field isomorphism give the same argument of the pinned character.
`Roots.left` uses the supplied orbit bijection, so its complement is
empty. On the ambient side `Roots.right` uses
[zero_restriction](LocalPrincipalAdaptedNormProof.md) at scalar one.
Nonzero weights give asymmetric roots with trivial characters.

## One normalization on the graph

The common bifactor $B$ uses these root products at each graph point and
the supplied lift at every ordered pair of graph points. Set
$a=\texttt{calibration}(m,n,R)$ and $d=\texttt{adjust}(n,a)$. Adjustment
leaves the relative bifactor unchanged. For $z=(x,y)$ and $w=(x',y')$ on
the graph, [orderedCoefficients](OrderedCoefficientsProof.md) and the
relative assertion of [leviBifactor](../SimultaneousTransfer/LeviBifactorProof.md)
for the first projection give
$$
\frac{r_d(x)}{r_d(x')}=B_n(x,x')=B(z,w),
$$
where $B_n$ denotes the Levi relative factor. This is `B.IsFactor` for
the pullback of $r_d$.

To prove absolute equality, first fix a graph point $z$. Its membership
makes the relation nonempty. At the point $(x_0,y_0)$ chosen by
[calibration](OrderedCalibration.md), the adjustment law gives
$$
r_d(x_0)=a\,r_n(x_0)=\frac{r_m(y_0)}{r_n(x_0)}r_n(x_0)=r_m(y_0).
$$
Apply the second assertion of `leviBifactor` to the second projection
with multiplier one, the two factor laws for $B$ and the ambient datum,
and this initial equality. It gives $r_d(x)=r_m(y)$ at $z$. On the empty
graph calibration is one and no base point is needed.
