# Descent of the Weyl group isomorphism

`Langlands.Ngo.Nonstandard.weylTwistIso` proves
[`WeylTwistIsoStatement`](PairedWeylTwist.md). Let $W,V$ be the two
[twisted Weyl groups](../ToralTwistWeyl.md) over $S$ for a common right
étale $D$-torsor $\rho$. Write $G,H$ for their split Weyl groups and
$r,r'$ for the two actions of $D$. Suppose $e:G\simeq H$ is a group
isomorphism with $e(r(d)w)=r'(d)e(w)$. The theorem gives the unique group
scheme isomorphism taking $w_s$ to $e(w)_s$ in every frame $s$. Only
equivariance of the supplied equivalence is needed for this descent step
in the paired comparison.

## Common coordinates

For a finite set $G$, write $G_S$ for the coproduct of copies of $S$
indexed by $G$. Given $x:T\to G_S$, pull back each summand along $x$.
Finite coproducts of schemes are van Kampen, so the pullbacks form a
coproduct decomposition of $T$. On the piece indexed by $w$, the
restriction of $x$ is the constant section with label $w$. Thus
`onLabels_ext` checks equality of maps out of $T$ by restrictions on which
$x$ has a constant label. This works for disconnected tests and for labels
in a different universe from $S$.

`relabel` uses [`ConstantFinite.extend`](../../GroupScheme/ConstantFinite.md)
to send the $w$-summand to the $e(w)$-summand. Checking composites on
summands gives the inverse for a bijective relabelling and the action of
$D$ on $G_S$ induced by $r$. In `withLabels` we precompose a Weyl chart
with relabelling. For $W$ we use the identity on $G$, and for $V$ we use
$e$. After a frame change $s\mapsto sd$, the latter chart sends a constant
$w$ to the point labelled $r'(d)e(w)=e(r(d)w)$ in frame $s$. Naturality
and `onLabels_ext` extend this calculation to every $x:T\to G_S$.
Consequently the two schemes have charts for the same action on $G_S$.

## Descent and the group law

[`TwistedSpace.comparison`](../EtaleTwistMap.md) applies
[`twistMap`](../EtaleTwistMapProof.md) to the identity of $G_S$ in both
directions. This descent uses the open fibres of the locally constant
transition between two frames to establish agreement, then glues on the
étale covering sieve of tests admitting a frame. Uniqueness of descent
makes the two composites identities. The chart formula for this comparison
on the $w$-summand gives $p(w_s)=e(w)_s$ for the resulting scheme
isomorphism $p$.

To check multiplication on a pair of test points, `multiplicative` first
uses `EtaleRightTorsor.hom_ext` to pass to a common frame, then writes
both points in its coordinates. Applying `onLabels_ext` twice makes both
labels constant at once. The multiplicative charts and
`ConstantFinite.point_mul` now reduce the calculation to
$e(wt)=e(w)e(t)$. The lemma
[`Semidirect.isMonHom_of_mul_comp`](../../GroupScheme/SemidirectProduct.md)
also gives preservation of the unit by cancellation. Thus `Grp.mkIso'`
lifts $p$ to an isomorphism of group schemes. Finally, `framed_ext` checks
equality of maps out of $W$ on tests with a frame and then on each label,
so the prescribed formula determines the isomorphism uniquely.
