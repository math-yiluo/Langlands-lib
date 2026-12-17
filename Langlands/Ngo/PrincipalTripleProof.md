# Uniqueness of the principal triple with prescribed pinned sum

`Langlands.Ngo.principalTriple` proves `PrincipalTripleStatement` from
[PrincipalAction](PrincipalAction.md). Fix a split pinning over a field
\(k\) satisfying `GoodCharacteristic`. Write \(c\) for `coxeterBound`
and \(d=c-1\) with natural subtraction. Set
\[
 e=\texttt{principalPlus},\qquad H=\texttt{principalH},\qquad
 f_0=\texttt{principalMinus},\qquad
 E=\operatorname{ad}(e),\qquad F=\operatorname{ad}(f_0).
\]
The theorem [`principalGrading`](PrincipalGradingProof.md) gives the
triple \((H,e,f_0)\), the bounded height grading
\(V_n=\texttt{principalGrade}\ n\) for \(E,F\), and complete reducibility
of this action. The field has characteristic zero or
characteristic greater than \(2c\), so the [graded splitting
lemmas](../Algebra/GradedSl2SplittingProof.md) apply with bound \(d\).

## The toral entry

Let \((h,e,f)\) satisfy `IsPrincipalTriple`. The differences
\(x=h-H\) and \(y=f-f_0\) satisfy
\[
 x\in V_0,\qquad Ex=0,\qquad Ey=x.
\]
Indeed, both toral entries belong to the Lie algebra of the pinned torus,
both bracket with \(e\) to give \(2e\), and each is the bracket of \(e\)
with the corresponding lowering element.

The argument in `zero_of_raised_highest` uses complete reducibility to
handle the arbitrary preimage \(y\). In degree zero the commutator
\(EF-FE\) acts by zero. Thus \(EFx=0\). Since \(Fx\in V_{-1}\), injectivity
of \(E\) in negative degrees (`IsGradedSl2.disjoint_ker_raise`) gives
\(Fx=0\). Now \(x\) belongs to \(W=\ker E\cap\ker F\). Both operators kill
\(W\), so it admits a stable complement \(U\). Decomposing \(y=w+u\) along
\(W\oplus U\) gives \(x=Ey=Eu\in U\). Hence \(x=0\), proving \(h=H\).

## The lowering entry

For an empty root system the final clause of `IsPrincipalTriple` gives
\(f=f_0=0\), including in characteristic two. Otherwise choose a root
\(i\). By `natAbs_height_add_one_le_coxeterBound` we have
\(c\ge |\operatorname{ht}(i)|+1\ge 1\), so \(d+1=c\).

With \(h=H\) we have \(Ey=0\) and, by Jacobi and \([e,f_0]=H\),
\[
 (EF-FE)y=[H,y]=-2y.
\]
The lemma `zero_of_highest_neg_two` applies
`IsGradedSl2.ker_raise_eq_iSup` to express \(y\) as a finite sum of
\(y_n\in V_n\cap\ker E\) with \(n\ge 0\). The operator
\(T=EF-FE+2\,\mathrm{id}\) kills \(y\) and acts on each \(y_n\) by
\(2(n+1)\). Independence of the grades forces every \(Ty_n\) to vanish.
For \(n>d\) the grade itself vanishes. For \(0\le n\le d\) the integer
\(2(n+1)\) lies between \(2\) and \(2c\), so its image in \(k\) is nonzero
by `IsGradedSl2.cast_ne_zero`. Thus every \(y_n=0\), and \(f=f_0\).

This argument imposes no homogeneity condition on \(f\). The canonical
pair satisfies the equations by the principal grading theorem, giving
both the reverse implication and the witness for unique existence.

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9 before Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The result concerns uniqueness with the pinned sum fixed and the toral
entry in the Lie algebra of the derived group. The proof uses the standing
characteristic bound of §1.1. The zero convention for tori is part of the
[triple equations](PrincipalTriple.md). The affine slice isomorphism in
Lemma 1.2.1 is separate.
