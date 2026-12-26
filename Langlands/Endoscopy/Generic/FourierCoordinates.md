# Fourier data in Lie algebra coordinates

`FourierCoordinatesStatement` is a change of variables for the
normalized Fourier transfer used by AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix
D.3, pp. 184–185. It allows one to compare the Lie kernel formulas
with orbital tests expressed in other vector space coordinates.

Let \(Q\) be a Lie kernel for an affine group scheme locally of finite
type over a nonarchimedean local field \(F\) of characteristic zero
and a unitary additive character \(\psi\). Let \(e\) be a continuous
linear equivalence from its Lie algebra to a finite dimensional
\(F\)-space \(Y\) with the module topology and Borel measurable
structure. Suppose \(\beta\) is a bilinear form on \(Y\) satisfying
\(\beta(e x,e z)=Q.\mathrm{pairing}(x,z)\).

Then \(\beta\) is symmetric and nondegenerate. The pushforward of
`Q.dx` by \(e\) is the self-dual measure for \(\psi\circ\beta\), and
`Q.gamma` is the Weil index of \(y\mapsto\psi(\beta(y,y)/2)\).
For any additive Haar measure on \(Y\) equal to that self-dual measure,
\[
  (\mathcal F_{\psi,\beta} f)\circ e=Q.\mathrm{hat}(f\circ e)
\]
for every Schwartz–Bruhat test \(f\) on \(Y\). Both transforms use
the positive sign. This lemma concerns the pairing data of the kernel
and requires no orbital integral identity.
