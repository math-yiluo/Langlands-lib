# Evaluation of the tensor cocycle of a norm-zero element

`Langlands.Tate.NormZeroCocycleStatement` is an elementary cochain
calculation motivated by the character-first cup product in Kottwitz,
*Stable trace formula: cuspidal tempered terms* (1984), §3.1.2.2, p. 620,
and the exponential sequence of Lemma 2.2, pp. 616–617. The calculation
below fixes the sign directly. The module states it for any commutative
coefficient ring \(R\).

Let \(G\) be finite and let \(A,D\) be \(R\)-linear representations.
For \(a\in Z^2(G,A)\) and \(x\in D\) with \(\sum_g gx=0\), put
\[
  z(g)=\sum_{t\in G}a(g,t)\otimes gt x .
\]
The statement asserts that `normZeroCochain` \(z\) is a one-cocycle for
the diagonal action on \(A\otimes_R D\). For any \(b\) satisfying
`IsDualCocycle`, namely \(b(gh)(v)=b(g)(v)+b(h)(g^{-1}v)\) with
each \(b(g)\) an \(R\)-linear form on \(D\), `evaluationCup` is
\[
  c(g,h)=(1\otimes b(g))(g z(h)).
\]
Here `contractRight` sends \(w\otimes v\) to \(b(g)(v)w\).
The second assertion is that \(c\) is a two-cocycle with
\([c]=(-\sum_g b(g)(x))[a]\) in ordinary \(H^2(G,A)\).
The scalar in parentheses is `dualSum`.

To derive the formulas, reindex \(z(g)\) by \(t\mapsto ht\) when
expanding \(g z(h)-z(gh)+z(g)\). The cocycle identity
\[
 g a(h,t)-a(gh,t)+a(g,ht)=a(g,h)
\]
leaves \(a(g,h)\otimes\sum_t ght x=0\). For the second assertion,
take \(k(g)=\sum_t b((gt)^{-1})(x)a(g,t)\). The same reindexing
gives
\[
 dk(g,h)=c(g,h)+\left(\sum_s b(s)(x)\right)a(g,h),
\]
since \(b((ht)^{-1})(x)-b((ght)^{-1})(x)=b(g)(ght x)\).
This also explains the negative sign in `dualSum`. In the integral
case, if \(b(g)(v)=L(g^{-1}v)-L(v)\) for a complex additive lift \(L\),
then `dualSum` is \(|G|L(x)\) by the norm-zero hypothesis. This last
interpretation explains the choice of normalization.
