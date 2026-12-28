# Signed exponents and the differential in a fixed model chart

In even degree $2(m+1)$ let $E$ be a complexification of a real chart of signs $z$, and put $Q=\texttt{EllipticFrame.frame}\ \rho\ E$. Write $Q^*$ for the paired transpose that transposes the matrix and interchanges both indices with their opposite axes. `rotationDifferential` assigns to an integral exponent $\xi$ the complex linear functional

$$T\longmapsto\sum_{i\in\mathrm{Half}(m)} \xi(\operatorname{chamberOrder}(i))\,(Q^*\operatorname{matrix}(T)Q)_{+i,+i}.$$

This extends the diagonal evaluation in `EllipticFrame.differential` to arbitrary signed placements. The sum includes the distinguished plane of the model, since the zero weight may have moved to another plane. The definition uses the split Lie algebra coordinates and the integral exponent directly.

## Change of chart

For a move $a$, `exists_ordered_chart` produces a chart $L$ of signs `planeSigns hn a z`. Its coordinates are those of $E$ read along `planeOrder hn a`, with each flagged pair exchanged. First realize the permuted signs using the count of positive planes. The complex `planeChange` to $E$ is real by `planeChange_real_iff`, because the signs were chosen to match. Conjugate the auxiliary real chart by this real isometry. Its complex transition agrees with the plane change on all real vectors, so the coordinate rule follows from `chartMove_apply`. This construction changes the chart. It requires no realization of $a$ by the real Weyl group in the original chart.

The paired transpose reverses multiplication and negates the Lie algebra matrix. Thus it also negates $Q^*\operatorname{matrix}(T)Q$, whose two diagonal entries on any pair are opposite. Applying the coordinate rule to the paired basis vectors identifies the columns of the frame for $L$. Its positive diagonal entry on each plane is therefore the corresponding entry in the original order with the sign of the exchange.

## Orbit calculation

Let $C$ be a chamber whose least weight is zero. For $\xi=C.\texttt{exponent}\ a$, reindex the sum by the plane order of $a$. The sign on each weight cancels the sign from the corresponding diagonal entry. The last term in this order vanishes. This proves `Chamber.rotationDifferential_exponent`, equality with `EllipticFrame.differential` in $L$ at `C.descending hn`.

For $m>0$, $\rho^2=d$ and $\bar\rho$ equal to $-\rho$ for even $m$ and $\rho$ for odd $m$, `Chamber.specialOrbit_exponent` applies `EllipticClifford.specialOrbit_differential_eq`. The full real special orbit is `signedOrbit` with those descending weights and signs `placementSigns hn z a`. This computes an orbit of functionals without asserting a character formula or Whittaker genericity.
