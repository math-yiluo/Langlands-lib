# Integral conjugates and the finite-order centralizer

Let \(K=\mathrm{GL}_{r+1}(\mathcal O_F)\) and let an element \(g\in K\)
have topological Jordan decomposition \(g=su\). `KPIntegralJordanSupport`
states that \(x^{-1}gx\in K\) exactly when \(x=zk\) with \(k\in K\),
\(zs=sz\), and \(z^{-1}uz\in K\). This identifies the support of the
orbital integrand for the characteristic function of \(K\).

The proof uses convergence of powers and closedness of \(K\) to see that
both parts of an integral conjugate are integral. The finite-order parts
before and after conjugation have equal characteristic polynomials over
\(F\) and hence over the residue field. They are annihilated there by
\(X^m-1\) for a common exponent \(m\) prime to the residue characteristic.
Thus `matrixConj_of_squarefree_annihilator_of_charpoly_eq` gives a residue
conjugator. The averaging argument in `KPIntegralTorsionConjugacy` lifts it
to an integral conjugator \(y\) with \((x^{-1}sx)y=ys\). Then \(z=xy\)
centralizes \(s\), and the topologically unipotent part stays integral
under conjugation by \(z\). Conversely, a conjugator of the form \(zk\)
with the stated properties preserves integrality of the product \(su\).

Reference. D. Kazhdan, *On lifting*, Lecture Notes in Mathematics 1041,
Springer, 1984, Lemma 3 in the proof of Lemma 3.2, pp. 226–227.
