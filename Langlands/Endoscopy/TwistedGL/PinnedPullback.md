# Pullback of normalized GL sections by the pinned twist

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.9 opening definition of $\theta^*$, Lemma 3.4.1(3) p. 70 and the left
rectangle in the proof of Theorem 3.4.2 pp. 71–72.

`PinnedPullbackStatement` states existence and uniqueness of the pullback
map on normalized product induction. This file describes the map and
states the result without proving it. It allows arbitrary smooth complex
inducing representations on the blocks of a $p$-adic general linear group,
and any continuous field automorphism $c$ over the base field whose square
is the identity. The group automorphism is the signed `glTwist`.

The twist takes the standard parabolic for $B$ to the one for the reversed
list. `thetaBlocks` reads the inducing tuple in reverse order and pulls
each representation back through the smaller pinned twist. A determinant
norm is inverted, so `thetaParameter` sends $s$ to $i\mapsto -s_{r(i)}$
for reversal $r$. The result is normalized induction for these reversed
data. The pullback on the original induced representation means that $g$
acts there by the original action of $\theta(g)$.

In the tensor model of `NormalizedIntertwining.induced` one must account
for the change in the indexing of the target values. Let $J$ be
`thetaTensor`, the linear equivalence given by reversing the tensor
indices. A `PinnedPullback` is an equivalence of the indicated
representations whose underlying linear map $L$ satisfies

$$
(Lf)(g)=J\bigl(f(\theta(g))\bigr)
$$

for every section and every $g$. Thus the formula is the pullback of
§1.9 with the original factors put into the target order. No Whittaker
functional or normalization of a Weyl intertwiner enters this formula.
