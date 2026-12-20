# The preceding derivative when the top vanishes

This is the calculation in Theorem C.4.4 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
pp. 175–176, using Lemma C.2.2 on p. 168. We work on the positive cone
of the Grothendieck group. Write $[p]$ for a single irreducible label and
$F$ for one derivative at $\rho |\cdot|^x$, $x>0$.

`PreviousDerivative F p k` packages the following inputs at a block of
multiplicity $k$. Write $k=2l+n+1$ with $n=0$ or $1$. Assume the packet
induction $[p]=A^l[r]$ by centered segments, the four projected Tadić
identities of `PairDerivative`, and nonvanishing of induction $B$ by the
shortened segment on nonzero positive classes. When $n=1$ we need a first
constituent $F[r]\ne0$, as obtained in the source from the embedding and
Frobenius reciprocity in multiplicity two. No packet induction, embedding
or reciprocity theorem is proved here.

Under $F^k[p]=0$, `reduced` gives $F^{n+1}[r]=0$. By `power`,

$$ F^{k-1}[p]=(k-1)!\,B^l F^n[r]. $$

The proof uses `PairDerivative.iterate` and $n!=1$. `odd` takes $n=0$.
`even` takes $n=1$ and applies `Packet.CuspidalDerivative.highest` to
show that $F[r]$ is a singleton. `nonzero` uses only the nonzero small
input, positivity of the factorial and preservation of nonzero classes
by $B$. With the one-cuspidal commutation and lifting rules and
factorial divisibility at order $k-1$, `single` applies the highest
derivative argument again and cancels the factorial coordinate by
coordinate. In particular the shortened induction itself is irreducible
in the sense of having one label with multiplicity one.

`DerivativeRank.integralCoeff` divides natural multiplicities by the
factorial before casting to the integer lattice. Off the divisibility
hypothesis this uses natural floor division. `divided_single` and
`previous` identify the resulting singleton and its complex counterpart
at the target rank, using support and the injective rank embedding.
Identifying the packet character in odd multiplicity and the standard
module quotient in even multiplicity requires additional representation
theory, including the MVW argument for the smaller derivative.
