# Compact descent for diagonal unitary orbital integrals

Let \(G\) be the product signature-unitary group and let \(H=G_z\) be the
centralizer of a diagonal point \(z\). For a diagonal point \(\gamma\) whose
spectrum is separated across the clusters of \(z\), matrix commutation with
\(\gamma\) implies commutation with \(z\). In fact, a matrix commuting with
\(\gamma\) has zero entries between distinct eigenvalues of \(\gamma\).
In particular, its entries between distinct eigenvalues of \(z\) vanish.
Hence \(G_\gamma\subseteq H\).

Given the compact family of spectra and test function \(f\) in
`exists_unitaryCompactDescent`, [UnitaryClusterCompactness](UnitaryClusterCompactness.md)
gives a compact set of left \(H\)-cosets containing all the conjugators into
the support of \(f\). The [quotient normalization](../../Analysis/Local/QuotientPositiveLifting.md)
provides a nonnegative compactly supported weight \(b\) whose integral on
each of those cosets is one for the reference centralizer measure.
The function `unitaryCompactConjugationAverage` uses this weight to form

\[
W(y)=\int_G b(g)f(g^{-1}y g)\,d\mu_G(g).
\]

The support of \(W\) is contained in the compact set of conjugates of the
support of \(f\) by the support of \(b\). Conjugation by each fixed \(g\)
is a real-linear map on the ambient matrix space, and the operators depend
continuously on \(g\). Applying
[CompactLinearParameterIntegralProof](../../Analysis/CompactLinearParameterIntegralProof.md)
to a smooth matrix extension of \(f\) therefore gives a smooth matrix
extension of \(W\).

At \(z\), the Weil formula applied to \(g\mapsto b(g)f(g^{-1}zg)\)
shows that \(W(z)\) is the orbital integral at \(z\). The factor \(f\) is
constant on each \(H\)-coset and the average of \(b\) is one wherever that
factor is nonzero.

For each \(\gamma\) in the family, transport its centralizer Haar measure
to \(G_\gamma\) viewed as a subgroup of \(H\). Give
\(G_\gamma\backslash H\) the resulting compatible quotient measure.
The [weighted integration in stages](../../Analysis/Local/QuotientCompactDescent.md)
applied to the compact orbit pullback of \(f\) identifies the original
orbital integral of \(f\) at \(\gamma\) with the integral of
`relativeUnitaryOrbitalFunction z γ W` on \(G_\gamma\backslash H\).
At the coset represented by \(h\) this integrand is \(W(h^{-1}\gamma h)\).

This is the compact-weight descent used in Harish-Chandra's proof of
the orbital derivative limit, Lemma 23 in *Discrete series for semisimple
Lie groups II*, Acta Math. 116 (1966), pp. 33–34. The construction uses
actual compatible quotient measures throughout.
