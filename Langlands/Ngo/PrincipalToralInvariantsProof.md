# Invariants on a line of nonzero principal degree

`Langlands.Ngo.principalToralInvariants` proves
`PrincipalToralInvariantsStatement`. Let \(k\) be algebraically closed and
let \(p\) be a split pinning of \(G\). Suppose \(t\) has principal degree
zero and \(v\) belongs to the piece of degree \(n\ne 0\). The proof
first conjugates \(t+v\) to \(t+cv\) for every \(c\ne 0\). At \(c=0\)
it proves equality of characteristics by polynomial evaluation.

## Realizing the dilations

Write \(d=\texttt{p.positiveScale}>0\). By
`principalGrade_eq_weightSpace_positiveGm`, the grading cocharacter
`p.positiveGm` acts on degree \(n\) through the power character of
exponent \(dn\). Evaluating at the point of \(\mathbb G_m\) given by
\(a\in k^\times\) therefore gives a single \(g\in G(k)\) with
\[
  \operatorname{Ad}(g)t=t,\qquad \operatorname{Ad}(g)v=a^{dn}v.
\]
For \(c\ne 0\), take a \(|dn|\)-th root of \(c\) by algebraic closure.
It is a unit. Use this root for \(a\) when \(dn>0\) and its inverse when
\(dn<0\). This gives \(a^{dn}=c\) even when the characteristic divides
\(dn\), since only existence of a root is needed.

## Specialization to the toral point

For arbitrary \(t,v\), `PrincipalToralInvariants.line t v` restricts
polynomial functions on the Lie algebra to \(t+Xv\). On a symmetric
algebra generator \(m\) from the cotangent space at the identity it gives
\(m(t)+X m(v)\), with the pairings supplied by `Lie.kernelFunctional`.
Checking these generators proves `PrincipalToralInvariants.eval_line`.
Evaluation at \(X=c\) is exactly `Lie.evaluation G k (t + c • v)`.

Now let \(f\) belong to `adjointInvariants G` and set \(q(X)=f(t+Xv)\).
Applying invariance at \(t+v\) to the element \(g\) above gives
\(q(c)=q(1)\) for \(c\ne 0\). Thus \((q(X)-q(1))X\) vanishes at every
scalar, including zero. Since \(k\) is infinite, `Polynomial.funext`
makes this a polynomial identity. Cancelling \(X\) and evaluating at
zero gives \(f(t+v)=f(t)\).

For any \(\chi\) satisfying `IsCharacteristicMap p χ`, the inverse of
its restriction isomorphism sends each toral invariant to such an \(f\).
The two evaluation maps thus agree on all pullbacks from the toral base.
Applying `algSpec` gives \(\chi(t+v)=\chi(t)\) as an equality of
\(k\)-points. The argument assumes no existence theorem for \(\chi\).

In particular `principalPlus_mem_principalGrade` allows the pinned sum
of simple root vectors for \(v\), with \(n=1\). The comparison is an
auxiliary result for the Jordan decomposition argument in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, §2.3, proof of
Proposition 2.3.1, p. 32 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
