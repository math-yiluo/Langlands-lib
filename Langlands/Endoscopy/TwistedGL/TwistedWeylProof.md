# The twisted Weyl action in the two GL block orders

`Langlands.Endoscopy.TwistedGL.twistedWeyl` proves `TwistedWeylStatement`.
The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3 pp. 67–69 and §3.4 pp. 69–70, especially the formula preceding
Lemma 3.4.1 and the calculation in part (2). The theorem concerns the
permutations of weight spaces and matrix coordinates. It uses the numerical
condition `Strings.Matches` and makes no claim about isomorphisms of
representations or normalization of intertwining operators.

## Reversal and coordinates

Write $r$ for reversal on any of the finite lists and $\theta(p)=rpr$.
For a list of rows of lengths $L_i$, the position of $(i,a)$ in the list
with reversed row lengths equals the reverse of the position of $(ri,ra)$
in the original list. Indeed, reversing both indices reverses lexicographic
order. Reversing the resulting position once more gives a strictly increasing
self-map of a finite linear order, hence the identity. The sum of the lengths
is unchanged, which justifies the cast between the two index types.

Applied to the lengths of `A.rows`, this argument identifies every size of
`B.reverse.flatten A.thetaRows` with the size in `A.first.reverse` and gives
`Strings.flatten_thetaRows`. Applied to the block sizes of a shape $C$, it
gives `rev_index_reverse` on matrix coordinates.

Let $P_C(p)$ denote `C.blockPermutation p⁻¹` and $pC$ denote `permutedShape C p`.
The inverse in the Lean expression for $P_C(p)$ occurs because `blockPermutation`
takes a map from target slots back to source slots. A coordinate in slot
$q^{-1}p^{-1}i$ reaches $i$ at the same internal position whether moved in
one step or two. Thus $P_C(pq)=P_{qC}(p)P_C(q)$. Also $\theta(p)$ takes
$C^{\rm rev}$ to $(pC)^{\rm rev}$ by comparison of sizes
(`permutedShape_thetaWeyl`). The two reversals of the internal coordinate
cancel in $\theta(P_C(p))$, so `thetaWeyl_blockPermutation` gives
$\theta(P_C(p))=P_{C^{\rm rev}}(\theta(p))$.

## The first order

For a target row $i$, put $j=r(\sigma^{-1}i)$. The matching condition gives
$\mathrm{width}_j(-a)=\mathrm{width}_i(a)$. By the weight symmetry proved
in `OrderedWeylProof`, the two rows have equal widths at every common
argument. Membership in the support is equivalent to positive width, since
each summand has positive dimension. Thus the supports agree, as do their
lengths and decreasing enumerations.

Transport the refined permutation $\tau$ along the equality of lengths to
get $\rho$. This gives the required heterogeneous equality. For a slot $k$
in row $\sigma^{-1}i$ of the twisted refinement, write $a$ for its inner
position. The reversed slot $rk$ in the first order has label $(j,ra)$.
By `refinedPermutation_apply_val`, $\rho k$ has label $(i,a)$, using equality
of row lengths to identify positions. Reflection inside row $j$ negates
the exponent. Equality of the two enumerations now gives
$E(\rho k)=-E(rk)$ for the doubled exponent $E$. The matching condition
then gives equality of the corresponding sizes. `refined_blockPermutation`
identifies $P_{C^{\rm rev}}(\rho)$ with the original outer coordinate
permutation $w$, where $C$ is the first shape.

Let $u$ be internal reversal. It preserves the outer label and negates $E$.
The formulas for $\rho$ show that $\rho\theta(u)$ and $u\rho$ agree on
both the outer label and the exponent. These determine a slot by the
first lexicographic order. Since $uC=C$, the coordinate composition and
twist formulas give $w\theta(w_1)=w_1w$. Cancelling $w_1$ gives

$$
w_2^{-1}w\theta(w_2)=w_2^{-1}w_1^{-1}w\theta(w_1)\theta(w_2).
$$

## The second order

The map $s=$ `secondOrder` takes the second shape to the first and acts
on coordinates by $w_2$. Starting from the reversed second shape, apply
$\theta(s)$, then $\rho$, then $s^{-1}$. The intermediate shapes are the
reversed first shape and the first shape. The final shape is the second,
and the coordinate permutation is $w_2^{-1}w\theta(w_2)$.

For $\rho'=s^{-1}\rho\theta(s)$ and $F=E\circ s$, cancellation of $s$ and
$s^{-1}$ gives $F(\rho'i)=-F(ri)$. The second lexicographic order makes
$F$ weakly decreasing. If $i<j$, then $rj<ri$ gives $F(ri)\le F(rj)$.
If also $\rho'j<\rho'i$, then $F(\rho'i)\le F(\rho'j)$, which gives the
opposite inequality after negation. Hence every inversion has equal weights.
