# The principal centralizer as a summand of the positive Borel

`Langlands.Ngo.principalBorelDecomposition` proves
[PrincipalBorelStatement](PrincipalDecomposition.md) using the graded
action supplied by [principalGrading](PrincipalGradingProof.md) and the
Lie algebras of the positive Borel and its unipotent radical.
Write \(A_n=\mathfrak g_n\) for the height spaces and put
\[
  E=\operatorname{ad}(x^+),\qquad F=\operatorname{ad}(x^-),\qquad
  C=\ker E,\qquad C_n=A_n\cap C.
\]
The lemmas `principalBorelLie_eq_iSup` and `principalUnipotentLie_eq_iSup`
in [PrincipalBorelIdentificationProof](PrincipalBorelIdentificationProof.md)
identify the two Lie algebras inside \(\mathfrak g\) as
\[
  \operatorname{Lie}B=\sum_{n\ge 0} A_n,\qquad
  P=\operatorname{Lie}U=\sum_{n\ge 0} A_{n+1}.
\]
Smoothness from the split pinning gives finite dimension. The principal
action satisfies `IsGradedSl2` with bound \(d=h-1\) using natural
subtraction, where \(h\) is `coxeterBound`. Thus `GoodCharacteristic`
gives characteristic zero or characteristic greater than \(2d\), as
required by the [graded splitting](../Algebra/GradedSl2SplittingProof.md).

## From the graded splittings to the direct sum

For \(n\ge 0\), `IsGradedSl2.splitting` gives
\[
   A_n=F(A_{n+1})+C_n,\qquad F(A_{n+1})\cap C=0.
\]
In particular the sum is direct since \(C_n\subseteq C\). By
`ker_raise_eq_iSup` the \(C_n\) for \(n\ge 0\) span \(C\), and
`disjoint_ker_raise` gives \(C_n=0\) for \(n<0\). In `positive_splitting`,
taking the sum of the displayed equalities and commuting the linear image
with sums gives \(\operatorname{Lie}B=F(P)+C\).

To check directness for the whole sum, consider \(EF\) on \(P\).
By `exists_raise_lower_eq` every vector of \(A_{n+1}\) for \(n\ge 0\)
is \(EFy\) for some \(y\) in that same degree. Summing the inclusions
gives \(P\subseteq EF(P)\). The image therefore has dimension at least
\(\dim P\), so rank–nullity gives \(P\cap\ker(EF)=0\). If \(x\in P\)
and \(Fx\in C\), then \(EFx=0\), hence \(x=0\). This proves both
\(F(P)\cap C=0\) and injectivity of \(F\) on \(P\).

## Dimensions

For \(n\ge 0\), `disjoint_ker_lower` gives injectivity on \(A_{n+1}\),
so the range of the restriction of \(F\) has dimension \(\dim A_{n+1}\).
Applying the dimension formula for a sum and intersection to the direct
sum in degree \(n\) proves `finrank_grade_kernel_add`, namely
\[
  \dim C_n+\dim A_{n+1}=\dim A_n.
\]
Finally `finrank_ker_raise` gives \(\dim C=\dim A_0\), and
[finrank_principalGrade_zero](PrincipalHeightProof.md) identifies this
with \(\operatorname{rank}_{\mathbb Z}X^*(T)\) for the full pinned torus.
This includes the central directions. For a torus the bound is zero,
\(P=0\) and \(C=C_0=\mathfrak g\).

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 pp. 9–10,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The direct sum appears immediately after Lemma 1.2.1 on p. 9. Ngô deduces it
from complete reducibility. The argument here uses the bounded graded action
directly and retains the standing characteristic hypothesis on p. 8. The
affine slice isomorphism of Lemma 1.2.1 is a separate assertion.
