# The graded splitting and the dimension of the highest vector space

`Langlands.Algebra.gradedSl2Splitting` proves
`GradedSl2SplittingStatement` from [GradedSl2](GradedSl2.md). Write
\(V_n=A(n)\) and \(K=\ker E\). The key step is to prove that \(EF\) is
invertible on each \(V_n\) with \(n>0\). This supplies a preimage of every
vector there under \(E\), with the preimage chosen in the image of \(F\).

## The commutator and injectivity

For \(x\in V_n\), `IsGradedSl2.pow_raise_mem` places \(E^r x\) in
\(V_{n+r}\). The formula in `IsGradedSl2.pow_raise_lower` is
\[
 E^{r+1}Fx = FE^{r+1}x+(r+1)(2n+r)E^r x.
\]
For \(r=0\) this is the commutator hypothesis. Applying \(E\) and commuting
it past \(F\) on \(E^{r+1}x\) adds \(2(n+r+1)\) to the coefficient, giving
\((r+2)(2n+r+1)\).

Suppose \(n>0\), \(EFx=0\) and \(x\ne 0\). Since \(n+d>d\), we have
\(E^d x=0\). Choose \(r\) with \(E^r x\ne 0\) and \(E^{r+1}x=0\).
Boundedness gives \(n+r\le d\), so both \(r+1\) and \(2n+r\) lie between
\(1\) and \(2d\). By `IsGradedSl2.cast_ne_zero` neither vanishes in the
field, in characteristic zero or in characteristic greater than \(2d\).
The formula then contradicts \(E^{r+1}Fx=E^r(EFx)=0\). This proves
`IsGradedSl2.raise_lower_eq_zero` and implies injectivity of \(F\) on
\(V_n\). Swapping \(E,F\) and replacing \(V_i\) by \(V_{-i}\) preserves
the hypotheses (`IsGradedSl2.reverse`), giving injectivity of \(E\) in
negative degrees.

## Splitting and dimension

For \(n\ge 0\), the injective endomorphism \(EF\) of the finite-dimensional
space \(V_{n+1}\) is surjective (`IsGradedSl2.exists_raise_lower_eq`). In
particular \(E(V_n)=V_{n+1}\) by `IsGradedSl2.map_raise_eq`. Given
\(y\in V_n\), take \(z\in V_{n+1}\) with \(EFz=Ey\). Then
\(y=Fz+(y-Fz)\), with \(y-Fz\in V_n\cap K\). If \(Fz\in K\), injectivity
of \(EF\) gives \(z=0\). Thus `IsGradedSl2.splitting` proves
\[
 V_n=F(V_{n+1})\oplus(V_n\cap K),\qquad F(V_{n+1})\cap K=0.
\]

For \(y\in K\), write \(y\) as a finite sum of homogeneous components.
Their images under \(E\) have distinct degree indices, so independence and
\(Ey=0\) force each image to vanish. The negative components are therefore
zero. This gives \(K=\sum_{n\ge 0}(V_n\cap K)\) in
`IsGradedSl2.ker_raise_eq_iSup`.

Put \(B=\sum_{n\ge 0} V_n\) and \(P=\sum_{n>0} V_n\). The restriction of
\(E\) to \(B\) has image \(P\) by degreewise surjectivity and kernel
canonically isomorphic to \(K\) since \(K\subseteq B\). Rank–nullity and
independence give
\[
 \dim P+\dim K=\dim B=\dim V_0+\dim P.
\]
Cancellation proves `IsGradedSl2.finrank_ker_raise`. The argument includes
\(d=0\), when \(P=0\), \(B=V_0=V\) and both operators vanish. No division
by two is needed.

## Origin

The motivating example is the principal action in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.1 p. 8 and §1.2 p. 9 around Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
There the height grading has maximal root height \(h-1\) for a nonempty
root system, and the Borel decomposition follows from complete reducibility
under the standing characteristic assumption of zero or \(p>2h\). The proof
here derives the graded linear algebra directly from the given operators.
The bound \(p>2d\) belongs to this calculation alone. The affine slice
isomorphism of Lemma 1.2.1 is outside the statement.
