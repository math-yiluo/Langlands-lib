# Whittaker tests for the even special orthogonal group

`EvenFiltrationStatement` specializes the ordinary Whittaker filtration
to the rational even special orthogonal group of
\(H^m\perp\langle 2,-2d\rangle\). This supplies test functions for
the generic packet argument in AGIKMS, Appendices D.1 and D.3.

Work over a nonarchimedean local field of characteristic zero with a
unitary additive character \(\psi\). Use the pairing
\(\beta=c\,\mathrm{lieTrace}\) and the corresponding pinned character
`evenWhittaker` of `evenUnipotent` with the same nonzero scalar \(c\).
Assume the module topology on the Lie algebra and an exponential chart
\(e\) taking zero to the identity. The unipotent subgroup is closed,
its character locally constant, and the pairing symmetric and
nondegenerate.

The Lie algebra contains the normalized shift \(x=S/2\) of
`EvenShiftStatement`. It is nilpotent with \(x^{2m}\ne0\), and
`EvenNegative` gives its negative simple root expansion with nonzero
coefficients after the indicated splitting and change of basis.
For \(D=[x,-]\) there are a compact open additive subgroup \(L\) and
\(s\in F^\times\) with \(s^k\to0\) such that
\[
 D^{-1}(z B)=z L+\ker D \quad(z\in F^\times),
 \qquad B=L^\perp
\]
for annihilation by \(\psi\circ\beta\).

With the stated local compactness, total disconnectedness and measure
structures, assume that group and Lie algebra Haar measures agree on
all sufficiently small compact opens through every conjugate of \(e\).
If `OrbitPatch` holds for a distribution \(R\) and dimension \(r\) at
\(x\) on the cells \(x+s^k B\) with the corresponding dilation radii,
then `WhittakerLattices` holds. In particular it gives stable compact
types approximating the pinned datum, with the eventual common phase
required for the ordinary coefficient calculation.
