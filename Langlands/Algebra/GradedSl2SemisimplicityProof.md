# Stable complements for bounded graded sl₂ actions

`Langlands.Algebra.gradedSl2Semisimplicity` proves
`GradedSl2SemisimplicityStatement` from `Langlands.Algebra.GradedSl2`.
Write \(A_n\) for the component of degree \(n\). A stable subspace is one
preserved by both \(E\) and \(F\). We will extend a stable subspace disjoint
from the given \(W\) by a whole string whenever the sum fails to fill \(V\).
The key is to detect when the sum contains a string using only its highest
vector. This works even if \(W\) has no specified grading.

## Lowering modulo a stable subspace

For \(x\in A_n\), `commute` proves by induction that
\[
  E F^{j+1}x-F^{j+1}Ex=(j+1)(2n-j) F^j x .
\]
The induction adds the commutator on \(F^{j+1}x\), of degree \(n-j-1\),
to the result of applying \(F\) to the preceding identity.

Suppose \(T\) is stable and \(Ex\in T\). Then `lower_mem` gives
\(F^r x\in T\) whenever \(r\ge 0\) and \(r>2n\). Start at
\(b=\max(r,n+d+1)\), where \(F^b x=0\) by the lower degree bound.
For \(r\le j<b\), we have \(2n<j\le n+d\), so \(n<d\) and \(n\ge-d\).
Consequently \(j+1\) and \(j-2n\) are both between 1 and \(2d\).
The characteristic hypothesis makes each a unit (`small_cast`). Descending
from \(j+1\) to \(j\), both terms on the left of the identity belong to
\(T\), so \(F^j x\in T\) follows. Two useful cases are

* If \(n<0\), take \(r=0\) to conclude \(x\in T\).
* If \(n\ge 0\) and \(Ex=0\), take \(T=0\) to get \(F^{2n+1}x=0\).

## Generation by highest vectors

For \(v\in A_m\) with \(Ev=0\) and \(0\le m\le d\), the same formula gives
\[
   E^r F^r v = c_r v,\qquad c_0=1,\qquad
   c_{j+1}=(j+1)(2m-j)c_j .
\]
For \(0\le j<2m\) both factors lie in \([1,2d]\), so `recover` supplies a
nonzero \(c_r\) for every \(0\le r\le 2m\).

Let \(T\) be stable and contain all homogeneous vectors of nonnegative
degree killed by \(E\). First consider \(y\in A_n\) for \(n\ge 0\).
Since \(E^{d+1}y=0\), `mem_of_nonneg` can induct on an exponent annihilating
\(y\). Exponent zero forces \(y=0\). Given \(E^{r+1}y=0\), the case
\(E^r y=0\) follows immediately by induction. Otherwise \(v=E^r y\) is a
highest vector of degree \(m=n+r\le d\), so \(v\in T\). As \(r\le 2m\),
`recover` shows that \(c_r y-F^r v\) is killed by \(E^r\). It still has
degree \(n\), hence belongs to \(T\) by induction. Since \(F^r v\in T\)
and \(c_r\ne 0\), this gives \(y\in T\).

Now descend through the negative degrees. For \(x\in A_n\) the preceding
degree step gives \(Ex\in T\), so `lower_mem` yields \(x\in T\).
The components span \(V\), giving \(T=V\) in `eq_top_of_highest`.

## Extending a disjoint stable subspace

Suppose a highest vector \(v\in A_m\) of nonnegative degree lies outside
\(T\). Its string \(v,Fv,\ldots,F^{2m}v\) spans a stable subspace \(S\)
by the commutation and termination formulas. In `disjoint_segment`, take a
vector of \(T\) of the form \(z+aF^r v\), where \(z\) lies in the span of
the earlier terms. Applying \(E^r\) kills those terms and gives \(a c_r v\)
in \(T\). Thus \(a=0\), and induction on the length of the segment gives
\(S\cap T=0\). The result `exists_string` packages these properties of \(S\).

Finite dimension ensures that among the stable subspaces disjoint from
\(W\) there is a maximal one, say \(U\). Apply the preceding argument to
\(T=W+U\). A missing highest vector would yield \(S\) as above, making
\(U+S\) a strictly larger stable subspace still disjoint from \(W\).
Indeed, if \(u+s\in W\), then \(s\in S\cap(W+U)=0\) and then
\(u\in U\cap W=0\). Maximality therefore forces every such highest vector
into \(T\), whence \(W\oplus U=V\). This includes \(d=0\), when the degree
shifts force both operators to vanish and each nonzero string has length one.

## Origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 pp. 9–10, uses complete reducibility
of the principal representation around Lemma 1.2.1. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
For a nonempty root system the maximal height is \(d=h-1\) and the paper
assumes characteristic zero or \(p>2h\). The proof here derives the abstract
linear algebra result directly from the grading and commutator, using only
characteristic zero or \(p>2d\). The construction of the principal triple
and the affine slice are separate questions.
