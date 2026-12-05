# Local integrability of the Fourier average of an elliptic test

`EllipticFourierAveragingStatement` states a full-center form of the
local-summability conclusion of Harish-Chandra's *Admissible invariant
distributions on reductive \(p\)-adic groups*, §1.5, Theorem 1.18,
printed p. 12, for unit conjugation on a finite-dimensional semisimple associative
algebra \(A\) over a characteristic-zero nonarchimedean local field
\(F\). The field and algebra universes are independent. The algebra
has its module topology and Borel \(\sigma\)-algebra.

Fix a regular elliptic element \(X\), and let \(g\) be a
Schwartz–Bruhat function supported in the conjugation saturation
of the regular elliptic points of \(C_A(X)\). Write
\(Q=A^\times/Z(A^\times)\), with its quotient topology and Borel
\(\sigma\)-algebra, and choose a Haar measure \(\nu\) on \(Q\).
The Fourier transform uses a nontrivial continuous unitary
additive character of \(F\), a symmetric nondegenerate
conjugation-invariant bilinear form on \(A\), and a regular
additive Haar measure \(\mu\) on \(A\).

For each Schwartz–Bruhat test \(f\), the inner integral in
\[
\Theta(f)=\int_Q
    \left(\int_A f(Y)\widehat g(q.Y)\,d\mu(Y)\right)d\nu(q)
\]
is an integrable function of \(q\). This is the full-center version of
the outer convergence in Lemma 1.15, printed p. 11.
There is a locally \(\mu\)-integrable function \(\theta\) with
\(\Theta(f)=\int_A\theta(Y)f(Y)\,d\mu(Y)\) for all \(f\).

The split component \(Z_{\mathrm{sp}}\) of the center in §1.4,
printed p. 10, acts trivially. The adjoint action in the source
integrals over \(G/Z_{\mathrm{sp}}\) factors through \(Q\). For a
semisimple algebra the center is a product of finite extensions of
\(F\). The units of each extension admit compact annular representatives
modulo \(F^\times\), so the kernel \(Z(G)/Z_{\mathrm{sp}}\) is compact.
The projection carries split-center quotient Haar measure to a
positive scalar multiple of Haar measure on \(Q\).

The regular centralizer is the Cartan subalgebra in this setting.
The support condition writes its elliptic regular saturation in terms
of commutation and the regular and elliptic predicates.
Theorem 1.18 also asserts local constancy on the regular set.
The proposition here concerns absolute convergence and the
locally integrable density.

`EllipticFourierWeightedAveragingStatement` inserts a continuous complex
weight \(w(q)\) of norm at most one into the inner kernel. It assumes
\(w(qt)=w(q)\) for every \(q\) and for \(t\) in some open identity
neighborhood of \(A^\times\), acting through the quotient. Both
absolute integrability of the scalar kernel and existence of a locally
integrable density hold for the resulting average. The weighted statement
extends the compact averaging argument underlying Theorem 1.18. The compact
averaging group can be chosen inside the identity neighborhood so that the
weight is constant along the average. A clopen subset of the central
quotient that is stable under these right shifts gives such a weight
through its indicator.
