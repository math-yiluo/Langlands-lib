# The two grades for a unitary group

The dual of the unitary group has full matrix Lie algebra. Let the outer
blocks have index set $I$ of size $k$ and the middle block index set $J$ of
size $N_0$. Use a middle matrix $H$ with $H^t=\epsilon H$ and
$\epsilon^2=1$. For the diagram involution take
$\epsilon=(-1)^{N_0+1}$. All matrices here are complex.

## The dual quotient and the connected action

Use the lower coordinates $(A,C,B)$ of `ReflectionQuotient` in positions
$21,32,31$. The trace pairing for `Unitary.gradesEquiv` takes the form

$$
 (P,S,Z)\longmapsto\left[(A,C,B)\mapsto
 \mathrm{tr}(PA)+\mathrm{tr}(-(SH)^t C)+\mathrm{tr}(ZB)\right].
$$

The change $S\mapsto -(SH)^t$ is invertible and each trace pairing is
perfect. Composing with the dual of the quotient equivalence gives the
claimed identification for every exchange and every middle refinement $R$.
For the Levi matrix $\mathrm{diag}(g,m,u^{-t})$, `intertwine` computes the
dual of inverse conjugation. The grade coordinates transform by

$$
 (gPm^{-1},\ uSHm^tH^{-1},\ gZu^t).
$$

Here $m^{-1}Rm\subseteq R$ suffices. The last term is the two standard
outer factors in matrix coordinates. `weight` shows that scaling both $g$
and $u$ by $z$ scales the two rectangular terms by $z$ and the square term
by $z^2$.

## The other Weil coset

With $D$ the ambient anti-block-diagonal matrix with blocks
$1,H,\epsilon 1$ in row order, `theta` is $X\mapsto-DX^tD^{-1}$.
On the lower coordinates it gives
$(-HC^t,-\epsilon A^tH^{-1},-\epsilon B^t)$. Assuming the induced middle
involution preserves $R$, `intertwine_theta` transposes this calculation
through the trace pairing. It gives

$$
 (S,P,-\epsilon Z^t).
$$

This exchange squares to the identity. It conjugates the connected action
to the action for $(u,Hm^{-t}H^{-1},g)$ by `flip_action`. Thus the two
mixed copies exchange and the tensor flip on the pure grade has sign
$(-1)^{2k+N_0}$ by `asai_sign`, giving Asai plus in even dimension and
Asai minus in odd dimension. The computations allow empty index sets.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.5 pp. 19–20, §1.7 p. 25, §2.2 pp. 39–40, A.3 pp. 140–141 and
A.5 pp. 147–148 for the conventions, quotient and factors. The lower
coordinate pairing and its equivariance proof are direct matrix calculations.
