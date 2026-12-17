# Equality of the support constants and the one-summand test

`Langlands.Endoscopy.CoTempered.oppositeEigenvalues` proves [the two-summand operator statement](OppositeEigenvaluesStatement.md) extracted from AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.3.2 and the ensuing reduction, pp. 107–109. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Write $R$ for the tempered intertwiner, $B$ for its invertible transport and $A$ for the co-tempered intertwiner. By the tempered relation, $Rj_i=r_i j_i$ for the inclusion of the $i$th tempered summand. `AubertTransport.actsBy` applies the supplied linear map on morphisms to this equation. Its two prescribed values give $Bk_i=r_i k_i$ on the corresponding co-tempered inclusion. In particular, $B$ preserves each co-tempered summand.

## The exceptional comparison

`ComponentwiseProportionality.constants_eq` uses just one nonzero subrepresentation $U$ preserved by $A$ on which $B$ acts by a scalar. The proof takes $U=\pi_1$. Suppose $c_+\ne c_-$. Choose $0\ne x\in U$ and decompose $x=p+m$ according to support in the identity component and the other component. The equality

$$
Ax-c_+ Bx=(c_- - c_+) Bm
$$

puts $Bm$ in $U$, since $Ax,Bx\in U$ and the difference of constants is invertible. If $m\ne0$, take $v=Bm$. If $m=0$, take $v=Bp=Bx$. In either case $v\ne0$ by invertibility, and the support permutation places $v$ in a single support subspace $I^b$. This argument uses the image of a support piece, so it also works when $B$ exchanges the two supports.

Let $g$ be the group element exchanging supports. Then $gv$ is nonzero, belongs to $U$ and lies in the opposite support $I^{-b}$. As $B$ acts by a scalar on $U$, we have $gBv=B(gv)$ on this vector. Equivariance of $A$ and the two restrictions from Corollary B.3.3(2) give

$$
c_{-b} B(gv)=A(gv)=gAv=c_b gBv=c_b B(gv).
$$

Cancelling the nonzero vector $B(gv)$ contradicts the unequal constants. `ComponentwiseProportionality.ordinary` now adds the two restrictions to obtain $A=c_+ B$ on the whole space.

## The common scalar and the reduction

The ordinary case starts with $A=c B$ from Corollary B.3.3(1), p. 161. The exceptional case has just given this equality with $c=c_+$. In both cases `OrdinaryProportionality.oppositeActions` obtains $A|_{\pi_i}=c r_i\,\mathrm{id}$. Each $r_i$ is nonzero since $B$ is injective and $\pi_i$ contains a nonzero vector. Thus the eigenvalues are nonzero and $c r_2=-c r_1$. Evaluating at a nonzero vector gives uniqueness of the scalar on each summand. This identifies any given scalar labels with the computed ones. If $\chi_2=-\chi_1$ and the action agrees with $\chi_i$ on either summand, uniqueness gives $\chi_i=c r_i$ and negation gives the remaining equality.

The proof retains the representation data, the two forms of the comparison, the Aubert transport, the support and invariance assumptions and the tempered relation of the statement. It does not prove the packet or normalization inputs, or select a summand on which to verify the desired character value.
