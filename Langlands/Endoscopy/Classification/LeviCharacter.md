# The character of normalized induction on a selected open subgroup

Let `L` be a packet group and let $H$ be an open subgroup of $L.X$.
All ambient tests $f$ are Schwartz–Bruhat functions on $L.X$. `Cut.test`
restricts them to $H$, and `Cut.measure` pulls the packet Haar measure back
along the open embedding $H\hookrightarrow L.X$.

## Parabolic data

A `LocalGroup.Cut L H` uses a locally compact, second countable,
nonarchimedean $H$ and closed subgroups $P=M\ltimes U$ of $H$, with
continuous projection $P\to M$. The radical $U$ must be unimodular
(`Aubert.General.IsUnimodularModulus`). This makes the inducing half modulus
on $P$ the inflation of its restriction to $M$ by
`Aubert.General.closedHalfCharacter_eq_comp_projection`. The normalization
of the chart alone only controls that restriction. The cut supplies a locally compact $M$ with
Haar measure $dm$, and a `SimultaneousTransfer.ParabolicChart` for the
identity automorphisms of $H$ and $M$. Both inclusions in the chart are
the usual inclusion of $M$ in $H$ and its radical is $U$. We require
$K$ compact open, $H=MUK$, and the measure formula
\[
 dh = ((m,u,k)\mapsto muk)_*(dm\,du\,dk).
\]
Here $dh$ is `Cut.measure` and $du,dk$ are the chart measures. The chart's
positive root agrees with `HaarModulus.closedHalfCharacter` on $M$, the
square root of the modulus of its action on $U$. With this convention
`Cut.constant` is the linear map given by
\[
 f_P(m)=\delta_P(m)^{1/2}\int_{U\times K} f(k^{-1}muk)\,du\,dk.
\]
It uses `ParabolicChart.constantTest` with trivial character.

`Cut.model` restricts a chosen packet model to $H$. `Cut.jacquet` applies
`Aubert.General.jacquetFunctor` to it, including the inverse half modulus.
`Cut.induce` uses `normalizedInductionFunctor` with the positive half modulus.

## Character identity

`LocalGroup.InductionCharacterStatement` asks for every such cut and every
smooth complex representation $\sigma$ of $M$ for which both $\sigma$ and
$i_P^H\sigma$ are admissible that
\[
 \operatorname{tr}_{dh}(i_P^H\sigma)(f|_H)
    = \operatorname{tr}_{dm}(\sigma)(f_P)
\]
for all $f$. Both traces are `Character.distribution`. Admissibility is
assumed separately on the two sides.

The motivation is the induction step after (A.2) in Xu, Appendix A,
p. 947, and the normalizations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
§1.3, pp. 17–18 and §4.4, p. 88. This formulation isolates the underlying
trace calculation for general parabolic data. In the intended applications
one may take the identity subgroup for tests on the identity component,
or the full group for outer tests supported off the identity component of
an even orthogonal group. In the latter case the full group itself acts in
the induction model. The character identity alone asserts neither that
these choices realize the Aubert operator nor that transfer preserves them.
