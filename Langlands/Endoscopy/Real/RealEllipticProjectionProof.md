# The connected torus lift in the two odd dual groups

`Langlands.Endoscopy.Real.realEllipticProjection` proves
[`RealEllipticProjectionStatement`](RealEllipticProjectionStatement.md).
Write $T$ for `EllipticProjection.torus m`. An element $(t,w)$ of $T$ has
$m$ ordinary multipliers $t_i$, a distinguished multiplier $t_*=1$, and a
real Weil element $w$. For every choice of signs $r$, the proof constructs
an injective homomorphism
$$
  \iota:T\longrightarrow (G_+\times G_-)\times W_{\mathbb R},\qquad
  (t,w)\longmapsto ((D_+(t)P_+(w),D_-(t)P_-(w)),w).
$$
Here $G_+$ and $G_-$ are the two odd special orthogonal groups in
[`EllipticBlockWeil.Factors`](RealEllipticBlockWeilStatement.md).
The sign $r_*$ at the distinguished pair enters the two axis signs
$s_+=r_*$ and $s_-=-r_*$. Both diagonal maps use only ordinary multipliers.

## A homomorphism on one block

Take a finite index set $I$, an index map $j:I\to\mathrm{Fin}(m)$, and
an axis sign $s$. The operator $D(t)$ fixes the final axis and acts on
pair $i$ by $\operatorname{diag}(t_{j(i)},t_{j(i)}^{-1})$.
`exists_diagonal` applies the inclusion of diagonal actions in the
proper isometries from [`realEllipticComponent`](RealEllipticComponentProof.md)
at the nonzero coefficient $s$. This supplies a quadratic isometry with
determinant one. `preserves_iff` converts preservation of the quadratic
form to preservation of the bilinear form, and `LinearEquiv.coe_det`
identifies the two determinant conventions. Thus the operator lies in
`Proper I s`. In `diagonal_hom`, multiplication of the reciprocal scalars
proves multiplicativity by equality on all vectors.

For weights $k:I\to\mathbb N$ let $P(w)$ be `parameter k s w`.
Before the common scalar normalization, `plane_formula` writes the action
on an ordinary pair as a reciprocal scaling composed with a swap if $w$
has odd parity. The scalar commutes with $D(t)$, and the swap exchanges
the two reciprocal entries. On the final axis $D(t)$ is the identity.
Consequently `intertwine` gives
$$
  P(w) D(t) = D(w\cdot t) P(w),\qquad
  w\cdot t = \begin{cases}t & w\text{ even},\\ t^{-1} & w\text{ odd}.
  \end{cases}
$$
This is the action `ellipticAction`. The conjugation identity lets
`block_lift` apply `SemidirectProduct.lift` on the full elliptic torus
L-group and then restrict the resulting homomorphism to $T$.

## The two blocks and the kernel

Use the inclusions of `Pos r` and `NegIdx r` as the two index maps.
In each block the weight at $i$ is `EllipticCross.rho r` at its ordinary
index, the number of weakly later ordinary indices of the same sign.
Taking the product of the two block maps and the Weil projection gives
both action formulas of `IsConnectedLift`.

A kernel element has $w=1$, so both normalized parameters are the identity.
In `kernel_coordinates` the vector with $(1,0)$ in every plane and zero
on the last axis recovers $t_{j(i)}$ in each first coordinate. Thus every
ordinary multiplier is one, since each ordinary index lies in one of the
two sign blocks. Membership in $T$ supplies $t_*=1$. This proves injectivity
also for an empty block and for $m=0$.

## Relation to the parameter comparison

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, p. 196, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3)
uses a parameter factored through an endoscopic embedding.
[Kaletha–Mezo, proof of Lemma 6.10.6, pp. 79–80](https://arxiv.org/abs/2605.06922v1)
uses the preimage of a torus image in the comparison diagram. The proof here
constructs the connected lift in the coordinate model of that diagram.
Identifying the lifts with pinned embeddings and proving a transfer identity
are separate questions.
