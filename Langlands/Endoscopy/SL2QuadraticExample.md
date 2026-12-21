# A quadratic example with the rank-zero multiplicities

The example uses the upper triangular Borel and the normalized principal
series in [SL2Model](SL2Model.md). In the symplectic convention of
Appendix A, p. 140, the form in dimension two is the standard alternating
form. The [binary symplectic isomorphism](../GroupScheme/SpecialLinearBinarySymplectic.md)
`Langlands.GroupScheme.SpecialLinear.BinarySymplectic.toSpecialLinear`
uses the two ordered basis vectors to identify its group with
$\mathrm{SL}_2(F)$. In particular the diagonal element with entries
$a,a^{-1}$ gives the $\mathrm{GL}_1$ action in both descriptions.

## The character

For a nonarchimedean local field $F$, `valuationSign F` is the
[continuous unramified character](../AllField/Group/GL/UnramifiedCharacterSupplement.md)

$$
\chi(a)=(-1)^{\operatorname{ord}_F(a)}.
$$

`valuationSign_ne_one` evaluates at a uniformizer, of order one.
`valuationSign_sq` uses $((-1)^n)^2=((-1)^2)^n$ for integral $n$.
For $F=\mathbb Q_3$, `padic_three_odd` checks the residue restriction
directly. If the residue characteristic were two, it would not divide
three, so $3$ would have valuation value one. In fact its multiplicative
valuation is strictly less than one.

## The two summands

Over a characteristic-zero nonarchimedean local field of odd residue
characteristic, `quadratic_pureJacquet` takes any nontrivial quadratic
quasicharacter. It uses the decomposition and irreducibility in
[`quadraticSplit`](SL2QuadraticSplitProof.md) and the vanishing of
intertwiners in one direction. The latter excludes equivalence of the
two summands. Irreducibility makes each summand nonzero. Applying
[`pureJacquet_of_isCompl`](SL2Residual.md) gives the following
isomorphisms for the **entire** normalized Jacquet modules, with $r$
the trivial line of $\mathrm{Sp}_0(F)$.

$$
 J(I(\chi))\simeq\chi\boxtimes(r\oplus r),\qquad
 J(V)\simeq\chi\boxtimes r,\qquad J(W)\simeq\chi\boxtimes r.
$$

`IsPureJacquet.not_double` rules out replacing $r$ by $r\oplus r$ on
either summand. The argument uses no prior Jacquet-line conclusion from
the decomposition. `padic_three_single` specializes to `valuationSign`
over $\mathbb Q_3$ and exhibits an irreducible summand with one copy
and without two copies.

The motivation is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A, p. 140, Definition C.2.1, p. 167, and Remark C.4.6,
pp. 176–177. The choice of the valuation sign and the field
$\mathbb Q_3$ is a specialization of the split calculation. The
coefficient operation at order one has divisor $1!$. The rank-one
packet interpretation requires separate information on the local
correspondence and induction of packets.
