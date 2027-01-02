# The ambient and proper Levi spectra

`SpectralAssembly.Statement` assembles the coefficient expression in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.3, pp. 1160–1161. The finite selections of proper terms
are those used in X.3.4, pp. 1162–1163. The assertion is conditional
on `SpectralPullback.Statement`.

Work over a nonarchimedean local field of characteristic zero with a
full lattice of ambient heights and a finite measure on its parameter
torus. A `Part` lists a finite family of discrete terms and a finite
family of endoscopic terms as in `SpectralPullback`. It gives two
numbers on a pair of tests, the integrals of the ordinary and transferred
spectra of that part.

Fix a family of ambient parts \(W_i\). The integrals on either side
must have finite support in \(i\) for each pair of tests. Each part
resolves in the virtual traces of the corresponding `EllipticMatrix.Block`
\(B_i\), with a constant label. Here resolution means the individual
trace expansions, or vanishing of the restricted transfer, specified in
`SpectralPullback`. Only the trace family of \(B_i\) is used. `replace`
installs a new coefficient matrix.

For a selection \(A\) of proper inducing families, `properTrace` is
the virtual trace on the normalized constant term, at the chosen
shift plus the pullback of the ambient parameter. `label` is the
ambient height of the inducing origin, expressed in the lattice.
Use a proper part \(P\) resolving in these functions with these labels.

The conclusion first supplies one matrix \(c_i\) for each ambient part,
independently of the proper selection. The integrated form of \(c_i\)
is the difference of the two integrals of \(W_i\). These forms again
have finite support on every test pair. For each \(A,P\) as above
there is a matrix \(a\) supported on equal origin heights such that
for all tests
\[
 \mathrm{source}(P,W)-\mathrm{target}(P,W)
   = \mathrm{ProperBlocks.pairing}(A,a)
     +\sum_i\mathrm{AmbientBlocks.term}(B_i[c_i]).
\]
Each side on the left includes its proper part and its sum of ambient
parts. The result does not require the two geometric trace identities
or the subsequent vanishing of the ambient terms. It assumes the
listed spectral parts and the single trace expansions.
