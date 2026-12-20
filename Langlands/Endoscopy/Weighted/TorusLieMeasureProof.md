# Proof of torus measure transport for a weighted class sum

`torusLieMeasure` proves [TorusLieMeasureStatement](TorusLieMeasure.md).
Fix the Lie sum data with ambient group $G$, the affine torus $T$ over $F$
and the topological group isomorphisms $f_c:T(F)\to H_c$ onto the
stabilizers of the class representatives. Give $T(F)$ the rational point
topology and its Borel σ-algebra. A torus is smooth, so the Library's
`rationalPoint_isTopologicalGroup`, `rationalPoint_t2Space`,
`rationalPoint_locallyCompactSpace` and
`rationalPoint_secondCountableTopology` make $T(F)$ a second countable,
locally compact, Hausdorff topological group. It is commutative.

## Existence and uniqueness

For a torus Haar measure $dt$, use the pushforward $(f_c)_*dt$ by each
$f_c$ as the stabilizer measure. Pushforward by a topological group
isomorphism keeps Haar measures Haar (`isHaarMeasure_map`) and keeps
right-invariant measures right invariant (`isMulRightInvariant_map`).
Here $dt$ is right invariant because $T(F)$ is commutative. It is regular
by the local compactness and second countability of $T(F)$, and
pushforward by a homeomorphism preserves regularity. Each $H_c$ is
closed, so the closed subgroup quotient theorem `compatibleMeasureExists`
gives a compatible measure on the left quotient $H_c\backslash G$.
Choosing one for each $c$ gives an element of `LieSumData.Measures`
induced by $dt$.

If two elements of `LieSumData.Measures` have the same stabilizer
measures, `LieSumData.quotient_scale` with factor one shows that their
quotient measures agree as well. So they are equal. An element induced by
$dt$ has stabilizer measures $(f_c)_*dt$, so it equals the one
constructed.

## The reduction test

Let $dt$ be the reduction measure in the chart $e$, and let $P$ be the
positive subgroup `torusPositive`. By `torusPositive_properties` it is
open, hence measurable. Note that $(f_c^{-1})^{-1}(P)=f_c(P)$.

If $m$ is induced by $dt$, pushing $m.dt_c=(f_c)_*dt$ forward by
$f_c^{-1}$ gives back $dt$, so `Measure.map_apply` gives
$$
 m.dt_c\bigl(f_c(P)\bigr)=dt(P)=\texttt{reductionMass}\ e .
$$
Conversely, suppose that every $m.dt_c$ gives $f_c(P)$ this mass. Then
$(f_c^{-1})_*\,m.dt_c$ is a Haar measure with the same mass on $P$. The
uniqueness clause of `reductionHaar` makes it equal to $dt$. Pushing
forward by $f_c$ gives $m.dt_c=(f_c)_*dt$.

## Scaling

Let $a>0$, let $m$ be induced by $dt$ and $n$ by $a\,dt$. Pushforward
commutes with a scalar (`Measure.map_smul`), so
$n.dt_c=(f_c)_*(a\,dt)=a\,m.dt_c$ for every $c$.
`LieSumData.quotient_scale` with this scalar then gives
$n.\nu_c=a^{-1}m.\nu_c$.
