# Twisted stack counts by localization on the coarse scheme

`FiniteTypeDMStatement` gives the coarse scheme version of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 136–140,
Propositions 8.1.6 and 8.1.13 with the variation in degree.
Let \(k\) be a finite field with \(\ell\) invertible in \(k\).
Assume `CompactExtension` data \(E\) on finite type schemes satisfying
`AgreesOnSeparated` and `HasLocalization`.

Take a Deligne–Mumford stack \(D\) with quasi-compact diagonal as in
`IsDMWithQuasiCompactDiagonal`. Suppose it has coarse scheme \(X\)
locally of finite type over \(k\). Let \(G\) be a commutative group
scheme locally of finite type acting on \(X\). Take a
`GeometricStackAction` lifting this action on geometric classes and
compatible with Frobenius powers.

Write \(c\) for the component projection on geometric group points
and \(\sigma\) for geometric Frobenius. The assertion concerns the
groupoids `A.Twists n` of objects equipped with a twisted Frobenius
isomorphism, for \(n>0\). If \(p_z\) is its group label, the mass is
\[
 M_n(\chi)=|(\ker c)^{\sigma^n}|
 \sum_{[z]}\frac{\chi(p_z)}{|\operatorname{Aut}(z)|}.
\]
The denominator includes the arrows of the geometric stack fibre.
In each case below the twist groupoids are finite in the groupoid
sense, and the same Frobenius restrictions work in all degrees.

* If \(G\) and \(X\) have finite type, use an invariant component
  character pulled back along \(c\) as \(\chi\). Then \(M_n(\chi)\)
  equals the alternating trace of the \(n\)-th powers of geometric
  Frobenius on the translation character spaces in \(E.H(X,i)\).
* Assume the component group is finitely generated and the geometric
  stabilizers on \(X\) are quasi-compact. Suppose a discrete torsion-free
  subgroup \(L\) gives represented finite type quotients \(Q=G/L\) and
  \(Y=X/L\). The assertion gives a descended action on \(Y\). For
  \(e:\overline{\mathbf Q}_\ell\simeq K\) and an invariant character
  \(\chi:G(\bar k)\to K^\times\) trivial on \(L(\bar k)\), it gives an
  invariant component character of \(Q\) inducing \(\chi\) via \(e\).
  The corresponding trace on \(E.H(Y,i)\), summed with alternating
  signs and transported by \(e\), equals \(M_n(\chi)\).

The reduction uses `DMComparisonStatement` to pass to coarse counts,
then `FiniteTypeTraceStatement` or `FiniteTypeLatticeStatement`.
Neither case requires separatedness of the scheme used for the trace.
The construction of \(E\) and the comparison with compactly supported
cohomology of the stack are separate geometric questions.
