# The finite Fourier correction for measured epsilon

This is a consequence of the compact correction in Mœglin–Waldspurger,
vol. 2, VIII.4.4(4)–(7), pp. 976–978, in the coordinates of VIII.1.7,
formulas (1), (2) and (4), pp. 950–952. Keep the hypotheses of
[TwistedMeasuredDefect](TwistedMeasuredDefect.md), including the
proper comparisons, the local induction hypotheses and the paired
germ expansions. The input belongs to the subspace vanishing near the
exceptional classes of VIII.4.4. In the fixed Haar coordinates the
ambient test carries the ambient measure line, the distribution the
dual Levi measure line and the output test the Levi measure line.
Regular values use the square root of the absolute Levi discriminant.

Write \(x=\epsilon_{\tilde M}(f)\) and
\(y=({}^c\theta_{\tilde M}-{}^c\theta^{\mathcal E}_{\tilde M})f\)
in the projected height coordinates of [TwistedLattice](TwistedLattice.md).
The subtraction order follows the link calculation for the defect
\(I^{\mathcal E}-I\). The display following VIII.4.4(5), p. 977, has
the opposite order, as discussed in [TwistedSchwartz](TwistedSchwartz.md).
The chosen origin identifies the affine heights with a lattice
\(\Lambda\). The spectral section has \(\tilde\lambda(X_0)=0\), and
the phase in the series is the positive lattice monomial on the
imaginary torus, with probability Haar measure for Fourier inversion.

`FiniteCorrection` records three conclusions.

* A finite set of heights depending on the input and coordinates
  suffices for all linear tests. The orbital components of \(x\) and
  \(y\) coincide at every other height.
* If the coefficients of \(y\) for a linear test \(\chi\) decrease
  rapidly, its Fourier series and that of \(x\) satisfy
  \[
  \widehat x_\chi(t)=\widehat y_\chi(t)+g_\chi(it)
  \]
  with \(g_\chi\) regular on the complex torus.
* For any set of linear tests and any given coroot directions, rapid
  decrease together with coroot rationality holds for \(x\) exactly
  when it holds for \(y\).

`TwistedMeasuredSpectrumStatement` supplies a single linear lift of
epsilon to almost compact functions before the choice of projected
Levi torus. Each function is bi-invariant under some compact open
subgroup. If the theta difference has the two spectral properties
for a family of tests, this same lift in the new height coordinates
is a Schwartz representative for their linear span and has the
prescribed regular defect values. The conditional assertion leaves
the spectral estimates for the theta difference as an input.
