# The open subgroup over the neutral Picard component

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.2.3 and
8.2.10 (especially the proof on p. 150), changes the volume in the local
mass formula by the number of rational points of a connected Picard group.
This module gives the subgroup calculation in the coordinates of
`Langlands.Ngo.Counting.PicardPoints`.

Let $J$ be an affine commutative group scheme locally of finite type over a
nonarchimedean local field $F$, with integral model $M$. Write $U$ for the
integral subgroup of $J(F)$. Extend points to the valued extension $L$ and
project to the quotient $P$ by the extended integral subgroup. Denote the
resulting homomorphism by $f$. For any homomorphism $q:P\to C$,
`componentOpen` is $B=\ker(qf)$. It is open because it contains $U$.
The intended $q$ is a component projection. Its geometric interpretation,
including identification of $B$ with integral points of a connected Néron
model in the application, is separate from this calculation.

Suppose the coefficient automorphism preserves the valuation ring in both
directions, its fixed elements come from $F$, and the Lang equation is
solvable on the extended integral subgroup. Let $s$ be the induced
automorphism of $P$. By `picardAut_fixed_iff`, rational points map onto
the fixed classes. Restriction therefore identifies $f(B)$ with
$D=\{p\in P:q(p)=1,\ s(p)=p\}$ by `componentImageEquiv`.
The kernel of $f$ is $U$ by integral descent, so `Subgroup.relIndex_ker`
gives `componentOpen_index`, the formula $[B:U]=\#D$ in the `Nat.card`
convention, with zero for an infinite cardinality.

If $D$ is finite, choose one lift per element of $f(B)$. The translates of
$U$ by these lifts form a finite compact cover of $B$.
`componentOpen_volume` then applies `Haar.relIndex_mul_measure` and takes
real values. For a left invariant measure $dt$ this gives
$$
\#D\,dt_{\mathbb R}(U)=dt_{\mathbb R}(B).
$$
Here the real values use `Measure.real`. For Haar measure both compact
open subgroups have positive finite volume.
