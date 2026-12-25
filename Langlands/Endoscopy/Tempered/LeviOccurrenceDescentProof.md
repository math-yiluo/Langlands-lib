# Proof of descent on the connected occurrences

The theorem `Langlands.Endoscopy.Tempered.leviOccurrenceDescent` proves
[`LeviOccurrenceDescentStatement`](LeviOccurrenceDescentStatement.md) in all
universe parameters `m h v x b j k`, for the type exactly as stated there. The
statement is the restriction step behind AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10
(p. 30) and Remark D.2.2 (p. 182): a natural family of paired operators on the
full inducing representations descends to one operator on each connected
label, and the twisted trace of a zero-extended test function is the sum of
the twisted traces over all occurrences. The proof uses only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Notation

Write \(R_c=\tau_c\circ\alpha\) for the pullback of the full inducing
representation \(\tau_c\) of \(M\) along the coordinate isomorphism
\(\alpha:L\simeq H\) of the open subgroup, as in the statement, and
\(A_c\) for the given extension of \(\tau_c\) to \(\theta\).

## Step 1: the relations on the connected coordinates

The extension property of \(A_c\) at \(\alpha(g)\) reads
\(A_c\tau_c(\alpha g)=\tau_c(\theta\alpha g)A_c\), and the compatibility
hypothesis \(\theta(\alpha l)=\alpha(wl)\) turns it into
\[
 A_c R_c(g)=R_c(wg)A_c\qquad(g\in L).
\]
Every \(L\)-intertwiner \(p:R_a\to R_c\) intertwines \(\tau_a\) and
\(\tau_c\) on \(H\), because \(\alpha\) is surjective onto \(H\); the
hypothesis `NaturalOn H τ A` then gives \(pA_a=A_cp\).

## Step 2: one operator for each label (`compressOnRetract`)

For a label \(d\), choose one occurrence \((a,i)\) with \(d(a,i)=d\) and an
equivalence \(e\) of the \(i\)-th summand of the splitting of \(R_a\) with
\(\pi_d\). The inclusion and projection of the splitting, transported by
\(e\), give \(L\)-intertwiners \(\iota:\pi_d\to R_a\) and
\(q:R_a\to\pi_d\) with \(q\iota=1\), by the retraction property of the
splitting. Put \(T=qA_a\iota\). For every intertwiner
\(p:\pi_d\to R_c\), naturality for \(pq:R_a\to R_c\), evaluated at
\(\iota x\), gives
\[
 pTx=A_cpx .
\]
Taking \(p=\iota\) gives \(\iota T=A_a\iota\), so \(T\) is injective
because \(\iota\) and \(A_a\) are. For surjectivity write
\(\iota y=A_az\); naturality for \(\iota q:R_a\to R_a\) gives
\(\iota Tqz=\iota qA_az=\iota y\), hence \(Tqz=y\). Applying the
injective map \(\iota\) and the relation of Step 1 verifies
\(T\pi_d(w^{-1}g)=\pi_d(g)T\). So \(T\) is an equivalence
\(C_d:\pi_d\circ w^{-1}\simeq\pi_d\) with \(pC_d=A_cp\) for every \(c\)
and every \(p\), not only for the chosen occurrence. The family \(C\) is
obtained by choice over the labels.

## Step 3: the trace identity

The restriction of \(\tau_c\) to the open subgroup \(H\) is admissible by
`ResidualSplitting.isAdmissible_comp_subtype_of_isOpen`. The theorem
`cosetRestriction` at \(r=1\), with the restricted Haar measure
\(\nu\circ\alpha^{-1}=\mu|_H\), identifies the left side with the twisted
trace of \(A_c\) on the restriction of \(\tau_c\) to \(H\) at the test
function \(f\circ\alpha^{-1}\). The theorem `twistedDistributionEquiv`
changes coordinates along \(\alpha\) and rewrites this as the twisted trace
of \(A_c\) on \(R_c\) at \(f\), with respect to \(\nu\).

In `occurrenceTrace`, the inclusions and projections of the splitting of
\(R_c\) resolve the identity, and `twistedDistribution_eq_sum_diagonal`
writes the trace as the sum over the splitting index of the twisted traces
of the diagonal blocks \(p_iA_cj_i\). For each \(i\), the relation of
Step 2 with \(p\) the inclusion composed with the inverse of the label
equivalence \(e_i\), followed by the projection, shows that this block is
the conjugate of \(C_{d(c,i)}\) by \(e_i\).
`twistedDistribution_eq_of_equivalent` identifies its trace with
\(\operatorname{tr}(\pi_{d(c,i)}(f)C_{d(c,i)})\). The sum runs over the
original splitting index, so each occurrence is counted once.
