# Ordinary rows from the normalized centralizer quotients

`ordinaryRows` proves [OrdinaryRowsStatement](OrdinaryRows.md) for every
nonzero scale $t$ and index $\gamma$. The proof enumerates the finite
subtype of representative indices whose conjugacy classes meet the chart.
This preserves the indexing of the sum even if several indices give the
same class.

## One representative

For a retained representative $y$, choose $v$ in the chart source with
$z=e(v)$ conjugate to $y$, and put $x=(t^2)^{-1}\cdot v$. Since the action
commutes with scalars, the orbit of $x$ is the preimage of the orbit of
$v$ under multiplication by $t^2$. The assumed closedness at $v$ and
continuity of this multiplication give closedness at $x$.

For any $u$ with $t^2\cdot u$ in the source, `OrdinaryRows.one` uses the
transporter equivalence and cancels the nonzero scalar to get

$$
 j^{-1}zj=e(t^2\cdot u)\quad\Longleftrightarrow\quad j^{-1}\cdot x=u.
$$

Taking $u=x$ identifies the centralizer of $z$ with the stabilizer of $x$.
Allowing $j$ to vary and composing with the conjugacy between $y$ and $z$
gives the orbit membership criterion for $u$. If $t^2\cdot(j^{-1}\cdot x)$
lies in the source, the displayed equivalence identifies its image with
$j^{-1}zj$. Conversely, if this conjugate lies in the target, apply the
chart inverse to it. The transporter equivalence forces the inverse image
to be $t^2\cdot(j^{-1}\cdot x)$. This gives both directions of the chart
condition in `InChartAt`.

## The common quotient measure

Write $z=a^{-1}ya$. `OrdinaryRows.move` pushes the two-sided Haar measure
on the centralizer of $y$ forward by conjugation by $a^{-1}$ and the
quotient measure forward by $[g]\mapsto[a^{-1}g]$. The identity-twist
cases of `isCompatible_map_twistedConj` and `twistedOrbitalIntegral_map_conj`
give compatibility with the original ambient Haar measure and equality of
the two unweighted orbital integrals.

`OrdinaryRows.realize` substitutes the stabilizer equality and uses the
transported quotient measure for both the Lie term and its `GroupClass`.
By `Weighted.RationalLie.closedOrbitEmbedding`, the map
$[j]\mapsto j^{-1}\cdot x$ is a closed embedding. The pullback of each
Schwartz–Bruhat test on the Lie space is therefore continuous with compact
support, hence integrable for the compatible regular quotient measure.
On the group side the integrand at $[j]$ is exactly $f(j^{-1}zj)$. Thus
the class recovers the original unweighted integral at $y$ for **every**
group test.

## Summation and dilation

Write $\rho=\operatorname{dilationRadius}(t)$ for the Haar modulus viewed
in $\mathbb C$. The group weight remains $w=T.\mathrm{factor}(\gamma,y)$.
The Lie weight is $w/\rho^d$, giving the weight identity of `InChartAt`
since $\rho\ne 0$.

For an omitted index, every conjugate lies outside the target. On tests
supported in the target, `OrdinaryRows.vanish` makes the corresponding
integrand zero on every coset. `Fintype.sum_of_injective` now identifies
`ordinarySum` with the row's `groupValue`, including the empty row.

Finally, `InChart` for `regularDilation d t φ` supplies the support
condition for this sum. When $\dim_F X=d+r$, the group weight contributes
$\rho^d$ relative to the Lie weight and the test contributes
$\rho^d/(\rho^2)^{d+r}$. Applying
[`Tempered.OrbitRow.groupValue_eq`](../Tempered/OrbitMatchingProof.md)
combines these factors and gives

$$
 \operatorname{ordinarySum}(T,\gamma,f)
 =((\rho^2)^r)^{-1} R_{t,\gamma}(\varphi).
$$
