# A uniform volume estimate for adjoint overlaps

For a compact subset $B$ of the rational Lie algebra $V$ write
$S_g(B)=\{z\in B:\operatorname{Ad}(g)z\in B\}$. For a connected reductive
group over a characteristic-zero nonarchimedean local field, a compact open
subgroup $K$ of its rational points and any two Haar measures $dg,dx$ on the
rational group and on the additive group of $V$, `AdjointOverlap.volume`
gives a finite positive bound independent of $g$ for
$$dg(KgK)\,dx(S_g(B)).$$
This estimate combines a double coset count and the local exponential change
of variables. The extension to general compact $B$ uses only a finite cover.

## The local estimate

Set $J=gKg^{-1}\cap K$. Left translates of $K$ in $KgK$ and left translates
of $J$ in $K$ are counted by the same finite index $[K:J]$. Thus
$$dg(KgK)\,dg(J)=dg(K)^2.$$
`coset_volume` combines `measure_doubleCoset` and
`measure_eq_relIndex_mul` with the compact open index bound.

By `ambientExponentialExists` there is $c>0$ such that $c\,dx(W)$ is the
$dg$-measure of the exponential image of any sufficiently small open
neighborhood $W$ of zero. The auxiliary `exp_near` uses the generating
representation and `AmbientExponentialProof.exists_chart` to take this
image inside $K$ after shrinking the domain. The chart sends zero to one
and is continuous there. Uniqueness of the Lie exponential identifies all
points in the exponential graph with chart values on this domain.

Take an open neighborhood $U$ in the resulting domain and put $W=S_g(U)$.
It is open and contains zero. If $h=\exp(z)$ for $z\in W$, then $h\in K$ and
$ghg^{-1}=\exp(\operatorname{Ad}(g)z)\in K$ by `exponentialNaturality`.
In particular $ghg^{-1}\in J$. The two translations in this conjugation
preserve $dg$, using `RationalLie.haar_right` for the right translation.
This gives $c\,dx(S_g(U))\le dg(J)$ in `local_volume`.

## Compact sets

`graph_volume` applies to any additive map $A$ on a topological additive
group. Choose a neighborhood $W_0$ of zero with $W_0-W_0\subset U$. Cover
$B\times B$ by $m$ translates of $W_0\times W_0$. For a translate meeting
the graph, choose a point $(w,Aw)$ of the graph in it. Every other graph
point $(z,Az)$ in that translate has $(z-w,A(z-w))\in U\times U$.
Translation invariance and finite subadditivity bound the measure over the
large box by $m$ times that over the small box. The cover is independent
of $A$. Taking $A=\operatorname{Ad}(g)$ yields the bound
$\max(1,m\,dg(K)^2/c)$.
