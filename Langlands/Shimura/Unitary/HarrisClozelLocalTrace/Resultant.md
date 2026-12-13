# Bounding the overlap of translates near singular twisted norms

For \(\sigma(M)=Jc(M)^tJ\) form \(P_M(X)=\det(X\sigma(M)-M)\).
`detect` evaluates the symbolic resultant of this polynomial and its
derivative, with degree parameters \(n,n-1\) in the natural numbers.
For invertible \(M\), factoring out \(\sigma(M)\) identifies the pencil
with \(\det(\sigma(M))\) times the characteristic polynomial of
\(M\theta(M)\). Hence `detect_iff` identifies nonvanishing with regularity.
Write \(F\) for `detect`. Under scaling by a fixed-field scalar it is
homogeneous of weight \(w=n(n-1)+n^2\). Under twisted conjugation by an
integral unit its valuation is unchanged, since the twisted norm changes
by conjugation and the extra determinant factors have valuation one.

Take \(D=\operatorname{diag}(\pi^i)_{0\le i<n}\). Its twisted norm has
diagonal entries of distinct valuations \(v(\pi)^{2i-(n-1)}\), so it is
regular. Write \(q=v(\pi)\) and \(v(F(D))=q^b\). The same valuation holds
for every \(A=uD\theta(u)^{-1}\) with \(u\) an integral unit.

For a matrix \(M\), the expression \(F(A-tM)\) on fixed-field scalars
agrees with a polynomial of degree at most a uniform \(D_0\). If
\(M=g_i+s_i A\) and \(v(F(g_i))\le q^r\), then at \(t=s_i^{-1}\) this
polynomial has valuation at most \(q^{r-2hw}\) for the \(2^h\) scalars of
[Interpolation](Interpolation.md). With \(D_0+1\) such indices the bound
at zero would be \(q^{r-2h(w+D_0)}\). Thus `saving` gives multiplicity at
most \(D_0\) whenever \(b<r-2h(w+D_0)\). This applies to arbitrary
matrices \(M\), even those outside the group.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
