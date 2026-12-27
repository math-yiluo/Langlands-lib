# Detecting integral toral tangents by one characteristic polynomial

`TorusSpectrumStatement` gives the algebraic criterion for choosing
invariant clopen cutoffs in the ordinary transfer step of AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3. The criterion is derived from the weight
decomposition of a split torus representation, as used for integral
lattice points in `Weighted.ToralIntegralProof`.

Let \(K\) be an algebraically closed field with an algebra structure over
a commutative ring \(R\). Let \(T\) be a split torus over \(K\) with a
representation \(\sigma:T\to\mathrm{GL}_n\) that is a closed immersion.
Fix a tangent vector \(t\) of \(T\) and a scalar \(c\in K\).

The coefficients of the characteristic polynomial of \(c\,d\sigma(t)\)
are integral over \(R\) if and only if \(c\,d\chi(t)\) is integral over
\(R\) for every character \(\chi\) of \(T\). Here \(d\chi(t)\) is the
infinitesimal coefficient of the value of \(\chi\) on the dual number
point \(t\). The scalar may be zero. The assertion does not require a
valuation or a choice of an integral model of the torus.
