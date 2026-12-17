# The Weyl orbit of labels on a regular arc

`rootPartition` proves [`RootPartitionStatement`](RootPartition.md). The discriminant calculation
in [`stratumDiscriminant`](StratumDiscriminantProof.md) shows that every arc in any of the strata
is generically regular. Thus the two claims reduce to the case of an arc
with nonzero discriminant.

For such an arc, `Local.cameralMonodromyOfRegularArc` gives a lift and an
inertia element $\sigma$ that rotates the cover of degree $|W|$ by the
prescribed primitive root $\xi$. Use this same $\sigma$ for every lift.
[`rootLabel`](RootLabelProof.md) gives the compatible rotations at the orders of all
Weyl elements and identifies stratum membership with `HasCameralLabel`.

Take any lift $x$ and put $w=\pi_x(\sigma)$ and $d=\operatorname{ord}(w)$.
Since $d$ divides $|W|$, `weylOrderUnit` implies that $d$ is nonzero in the
field. Apply [`kummerSeries`](KummerSeriesProof.md) at degree $d$ and
[`cameralSeries`](CameralSeriesProof.md) to
write $x$ in twisted series coordinates. In the resulting Cartan stratum,
the first nonzero coefficient of root $i$ occurs at some $m_i$. The lemma
`root_orders` uses `PowerSeries.order_eq_nat` and `KummerSeries.order` to
show that `HasScaledOrder` at scale $d$ holds for that root exactly at
$m_i$. This gives a label and uniquely specifies its integers at that lift.

Now start with any label and a lift realizing it. By transitivity all
other lifts are obtained by precomposing with `toralAction` of some
$g\in W$. Conversely, each such translate is a lift because $g$ fixes
every invariant. In `labels_of_lift`, `Local.monodromy_comp` gives
$g^{-1}wg$ as the translated monodromy at $\sigma$. Conjugation preserves
$d$, and `toralAction_linear` takes the form for $i$ to that for $g i$.
The unique scaled order on the translated lift is therefore $m_{g i}$.
This gives both directions of the asserted orbit description.
