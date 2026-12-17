# Constant terms on regular transfer rows: proof

`Langlands.Endoscopy.SimultaneousTransfer.rowRestriction` proves
[`RowRestrictionStatement`](RowRestriction.md), the conditional criterion
for the relevant and irrelevant equations of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.11 (1)–(4),
pp. 95–96. The proof is finite linear algebra on the
[orbital quotients](../SimultaneousTransfer.md). It uses only the
hypotheses packaged in `Matching.Restricts` and
`Matching.EmptyRestriction`, and holds for any transfers $T,S$ realizing
the rows, unique or not.

## Notation

For a test family $A$ write $q_A$ for the class map `A.classOf` and $A_i$
for the evaluation `A.eval i` on the quotient $A.Q$, so that
$A_i(q_A f)$ is the orbital form `A.orbital i f`; this holds by definition,
since `A.eval i` is the lift of `A.orbital i` through the quotient. For a
matching $m$ from $A$ to $B$ and a regular index $j$ write $m_j$ for the
finitely supported coefficient vector `m.coeff j`. All sums below are
finite: a sum indexed by $i$ runs over the support of $m_j$, one indexed
by $h$ over the support of the vector in front of $C_h$.

## Transfer on classes

`Matching.IsTransfer.eval_apply` restates `m.IsTransfer T` on classes:
for every regular $j$ and every $x\in A.Q$,

$$
 B_j(Tx)=\sum_i m_j(i)\,A_i(x),
$$

that is, `B.eval j (T x) = Finsupp.linearCombination ℂ A.eval (m.coeff j) x`.
Choose a representative $x=q_A f$ by surjectivity of the quotient map.
The transfer identity gives $B_j(T q_A f)=\sum_i m_j(i)\,A.\mathrm{orbital}_i(f)$,
the value of `m.row j` at $f$. Both sides are expanded as sums over the
support of $m_j$, and the summands agree since
$A.\mathrm{orbital}_i(f)=A_i(q_A f)$.

## The relevant clause

Let `m.Restricts n c r` hold with separating set $s$, and let $T$ realize
$m$ and $S$ realize $n$. Two linear maps agree when they agree at every
$x\in A.Q$, and the separation hypothesis reduces $r(Tx)=S(cx)$ to
$E_k(r(Tx))=E_k(S(cx))$ for each $k\in s$. For such $k$ take the regular
index $j$ of $m$, the scalar $b$ and the vectors $w_i$ supplied by the
hypothesis. On the left, the pullback identity $E_k\circ r=bB_j$ and the
lemma above give

$$
 E_k(r(Tx))=b\,B_j(Tx)=b\sum_i m_j(i)\,A_i(x).
$$

On the right, the lemma for $S$ and the coefficient identity
$n_k=b\sum_i m_j(i)\,w_i$ give

$$
 E_k(S(cx))=\sum_h n_k(h)\,C_h(cx)
 =b\sum_i m_j(i)\sum_h w_i(h)\,C_h(cx).
$$

The scalar $b$ comes out by linearity, and the regrouping of the double
sum is `Finsupp.linearCombination_linearCombination`. Both sides are now
$b$ times a sum, so it suffices that the two sums over the support of
$m_j$ agree. They are compared term by term: for $i$ in that support the
source hypothesis
$A_i(x)=\sum_h w_i(h)\,C_h(cx)$ is exactly the equality of the summands.
Hence $r\circ T=S\circ c$.

## The irrelevant clause

Let `m.EmptyRestriction r` hold with set $s$ of indices of $E$, and let
$T$ realize $m$. To prove $r\circ T=0$ fix $x\in A.Q$. The separation
hypothesis reduces $r(Tx)=0$ to $E_k(r(Tx))=0$ for each $k\in s$. For the
regular index $j$ and the scalar $b$ attached to $k$, the pullback identity
and the lemma above give

$$
 E_k(r(Tx))=b\,B_j(Tx)=b\sum_i m_j(i)\,A_i(x)=b\cdot 0=0,
$$

since $m_j=0$ and a linear combination with zero coefficients is the zero
form. No transfer on the smaller space enters this clause.
