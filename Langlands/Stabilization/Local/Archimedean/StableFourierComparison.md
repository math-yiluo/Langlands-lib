# Fourier comparison on the unstable kernel

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.3, pp. 1105–1107, (2)–(5). Fix a stable elliptic distribution at the
bottom Levi. The input $K$ models the kernel of the stable projection on
the ambient $K$-finite test classes. The test space $M$ is at the Levi and
$R$ takes constant terms. Distributions include the dual measure line.
Write $D_0\subset D$ for the stable subspace of elliptic distributions.

Use `RhoSpectrum` and `WeightedReal.heightCoefficient` with twist
$2\pi i t$ in Euclidean coordinates, negative Fourier phase in the height
variable, and the self-dual measure. `HeightSpectrum` expresses that a
spectrum restricts on this axis to a Schwartz function whose Fourier
transform gives the prescribed heights. For $f\in K$ the given identity is
\[
 Y_f(X)=Z_f(X)+\mathcal F\big(I(\sigma(\cdot),R f)\big)(X).
\]
Here $Y,Z$ model evaluation of the compact and compact rational stable rows,
respectively. This is (2) evaluated using IX.6.3 on the rational term, for
one tensor $\sigma$. The inputs on spectra are the existence of an entire
spectrum for $Y_f$, and spectra for $Z_f$ holomorphic off finitely many
exceptional hyperplanes, uniform for each finite set of compact types.

`EllipticTests` specifies representatives of a basis of $D/D_0$, entire
evaluations agreeing with $I$ on the axis for $f\in K$, and annihilation of
$D_0$ there. It includes `AxisLines` for the complexification and the complex
interpolation (5) for these representatives on unstable tests of bounded
types. This last hypothesis goes beyond interpolation at imaginary
parameters alone. `GammaPresentation` supplies the multiplier expansions
and the positive relative rank and coordinate hypotheses of IX.5.15.

`StableFourierComparisonStatement` takes `GammaOneStatement`,
`GammaContinuationStatement`, `GammaOneSeparationStatement` and
`SigmaStabilityStatement` as premises. It gives (3) on the imaginary axis
for any such spectra $C,B$ of $Y_f,Z_f$,
\[
 C(\operatorname{axis}(t))=B(\operatorname{axis}(t))+I(\sigma(t),R f).
\]
It gives `FinitePoles` as in (4) for the quotient expansion, membership of
$\sigma$ in the image of $U\otimes D_0$ and vanishing of the entire Schwartz
pairing on each $f\in K$. This comparison treats a fixed elliptic tensor.
Identifying the heights and spectra of the geometric rows is a separate input.
