# Parabolic constant terms of elliptic tests and their Fourier transforms

`EllipticFourierConstantTermStatement` concerns a finite-dimensional
associative algebra \(A\) over a characteristic-zero nonarchimedean
local field \(F\), with the module topology and its Borel
\(\sigma\)-algebra. The field and algebra universes are independent.
The Fourier data are a nontrivial continuous unitary additive
character of \(F\), a symmetric nondegenerate conjugation-invariant
bilinear form on \(A\), and a regular additive Haar measure on \(A\).

For a noncentral idempotent \(e\), write \(M=C_A(e)\) and
\(N=eA(1-e)\). If \(f\) is a Schwartz–Bruhat test supported on
elliptic points, both \(f\) and \(\widehat f\) have zero
unaveraged constant term
\[
Y \longmapsto \int_N f(Y+Z)\,dZ,\qquad Y\in M,
\]
for every additive Haar measure on \(N\). Here a point is
elliptic when all its commuting idempotents are central in \(A\).

To prove the vanishing for \(f\), fix \(Y\in M\) and \(Z\in N\).
The commutator action of \(Y-te\) on \(N\) is that of \(Y\)
minus \(t\) times the identity. This action is invertible off
the finite root set of its characteristic polynomial at \(Y\).
For each such \(t\), choose \(U\in N\) with
\([Y-te,U]=Z\). Conjugation by \((1+U)^{-1}\) sends \(Y-te\)
to \(Y-te+Z\). The element \(Y-te\) commutes with \(e\), so
its conjugate cannot be in the support of \(f\). Continuity
at \(t=0\) gives \(f(Y+Z)=0\). The Fourier constant-term
identity then gives the vanishing for \(\widehat f\).

This is the constant-term argument of Harish-Chandra's
*Admissible invariant distributions on reductive \(p\)-adic groups*,
§1.5, Lemma 1.17, printed p. 12, adapted to the noncentral
idempotent parabolics of \(A^\times\). The density argument along
\(Y-te\) proves the required support vanishing, and the Fourier
commutation is the identity of §1.2, Lemma 1.4, printed p. 6.
