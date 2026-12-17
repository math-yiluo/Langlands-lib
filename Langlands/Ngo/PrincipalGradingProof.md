# The principal action on the full Lie algebra

`Langlands.Ngo.principalGrading` proves `Langlands.Ngo.PrincipalGradingStatement`
using `Langlands.Ngo.principalConstruction` from `Langlands.Ngo.PrincipalConstructionProof`
and the height and graded action theorems.
For a split pinning \(p\) over \(k\), write \(A_n=\texttt{principalGrade}\ p\ n\),
\(h=\texttt{coxeterBound}\ p.\texttt{base}\) and \(d=h-1\) with subtraction
in the natural numbers. Assume that the characteristic is zero or exceeds
\(2h\), as in `GoodCharacteristic`.

## The two height bounds

By the definition of the finite supremum, every root \(a\) satisfies
\(\max(0,\operatorname{ht}(a)+1)\le h\). Applying the same inequality to
\(-a\) and using `RootPairing.Base.height_reflectionPerm_self` gives
\[
  |\operatorname{ht}(a)|+1\le h.
\]
This is `natAbs_height_add_one_le_coxeterBound`. If \(|n|>d\), then \(n\ne0\)
and no root has height \(n\). The supremum of the corresponding root spaces
is therefore zero (`principalGrade_eq_bot_of_lt_natAbs`). This leaves the
entire toral Lie algebra in degree zero, including its central directions.

If there is a root, the inequality also implies \(h\ge1\). Hence \(2\) is
nonzero in \(k\) by `IsGradedSl2.cast_ne_zero` applied with bound \(h\).
Together with the empty case this gives `GoodCharacteristic.isEmpty_or_two_ne_zero`,
the hypothesis needed for the principal construction.

## The chosen triple and the graded relations

Write \(e=\texttt{principalPlus}\ p\), \(H=\texttt{principalH}\ p\) and
\(f=\texttt{principalMinus}\ p\). The construction gives a lowering vector
in \(A_{-1}\) satisfying the principal triple equations with \(H\) and \(e\).
Thus the existence branch of `principalMinus` applies. Its choice satisfies
both properties by `principalMinus_spec_of_exists`.

`principalHeight` gives an internal direct sum of the \(A_n\), places \(e\)
in \(A_1\), and shows that Lie brackets add degrees. Consequently
\(E=\operatorname{ad}(e)\) raises degree by one and
\(F=\operatorname{ad}(f)\) lowers it by one. For \(x\in A_n\), the Jacobi
identity, the triple equation \([e,f]=H\) and the action of \(H\) from the
construction give
\[
 E(Fx)-F(Ex)=[[e,f],x]=[H,x]=2n\,x.
\]
`isGradedSl2_of_principalTriple` combines these facts with the support bound.
It works for any lowering vector satisfying the degree and triple conditions.

## Nilpotence and complete reducibility

`IsGradedSl2.pow_raise_eq_zero` proves the nilpotence bound for any such
bounded action. It suffices to include every \(A_n\) in the kernel of
\(E^{2d+1}\), since these subspaces span. Outside \([-d,d]\) the source is
zero. Inside that interval `IsGradedSl2.pow_raise_mem` puts the image in
\(A_{n+2d+1}\), which is zero since \(n+2d+1\ge d+1\).

Smoothness gives finite dimensionality of the Lie algebra over \(k\).
`GoodCharacteristic.sl2_bound` gives characteristic zero or characteristic
larger than \(2d\). Thus `Langlands.Algebra.gradedSl2Semisimplicity` supplies
an \(E,F\)-stable complement to every \(E,F\)-stable subspace over \(k\).

For a nonempty root system the exponent is \(2h-1\). For an empty one,
\(h=d=0\), the pinned sum is zero and the triple condition forces \(f=0\).
The exponent is one and the argument includes characteristic two.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9 before Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The height argument gives the exponent in §1.2. The proof uses the explicit
homogeneous construction and graded complete reducibility. The empty-root
convention comes from `Langlands.Ngo.PrincipalAction`. Uniqueness of the
triple and the affine slice are separate statements.
