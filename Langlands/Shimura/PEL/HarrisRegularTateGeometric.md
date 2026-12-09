# The regular prime-adic Tate representation in every characteristic

Let \(K/E\) be the quadratic extension of number fields, \(A\) a \(K\)-algebra, and \(X/S\) an
abelian scheme of relative dimension \([E:\mathbb Q]\,n^2\) with a rational endomorphism action
\(i:A\to\operatorname{End}^0(X)\). Assume the prime \(p\) is a unit in \(\Gamma(S,\top)\) and that
matrix splitting charts `φ : PlaceCharts K A (rationalPrimePlace p) n` are given at the
places of \(K\) over \(p\), with an index `i₀ : Fin n`.

`harrisRegularTateEquiv φ i₀ hdim hp s` is, for every geometric point
\(s:\operatorname{Spec}\Omega\to S\) with \(\Omega\) algebraically closed of any characteristic,
a \(\mathbb Q_p\)-linear isomorphism from \(\mathbb Q_p\otimes_{\mathbb Q}A\) to the rational
\(p\)-adic Tate module \(V_pX_s\) (`Tate.PrimeAdic.Rational X (Over.mk s) p`) that intertwines
left multiplication with the action `leftPrimeTateAlgebraAction X (Over.mk s) i`. In other
words \(V_pX_s\) is free of rank one over \(\mathbb Q_p\otimes A\).

It is the version without a characteristic assumption of `harrisRegularPrimeTateEquiv` in
`Langlands.Shimura.PEL.HarrisKottwitzRegularPrimeTate`, which requires \(\Omega\) of
characteristic zero. The point \(s\) may lie over a prime of positive characteristic different
from \(p\). This is the situation of a PEL moduli problem over a base where some residue
characteristics are positive. In Kottwitz, *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. 5 (1992), §5, printed pp. 389–391, a level structure is an orbit,
under the level group and invariant under the fundamental group, of algebra-linear
isomorphisms from the scalar extension of the model module to the Tate module away from the
residue characteristic that preserve the alternating forms up to a scalar. At an auxiliary
prime \(p\) with the chosen matrix charts, `harrisRegularTateEquiv` supplies the underlying
module isomorphism for the regular model \(\mathbb Q_p\otimes A\); it does not treat the forms.

## Proof

`Tate.PrimeAdic.geometricPrimeAdicRank` shows that \(V_pX_s\) is finite-dimensional of
dimension \(2[E:\mathbb Q]n^2=[K:\mathbb Q]n^2\). The trace of \(a\in K\) acting through \(i\) is
`primeEndomorphismTraceAt X (Over.mk s) p (i a)`; by `primeEndomorphismTraceAt_mem_range`
(module `Langlands.AbelianScheme.Tate.GeometricTraceRationality`) it is rational in every
characteristic, so `ratLift` turns this trace into a rational functional
\(t:K\to\mathbb Q\). The matrix chart criterion `padicRegularRepresentationEquiv` then supplies
the regular-module isomorphism, exactly as in the characteristic-zero construction, where the
rational functional came from the geometric trace comparison instead.
