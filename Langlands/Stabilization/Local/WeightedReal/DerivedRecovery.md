# Recovery on real derived cosets

In the proof of (6) in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), V.2.1, p. 497, the authors separate the parts
of a geometric distribution over distinct points of
\(G_{\rm der}(\mathbb R)\backslash\tilde G(\mathbb R)\).
`DerivedRecoveryStatement` isolates this step before any central translation
or averaging. It uses `realArchOrbital` for an affine connected reductive
real group with geometrically inner twist, with the real orbital integral
theorem as in `RealMultiplierStatement`.

In the chosen chart let \(N\) be the image of the real points of the derived
group. Suppose a continuous form \(\delta\) on the orbital quotient is
supported on a set \(S\) contained in the union of the distinct cosets
\(Nx\) for \(x\) in a finite set \(s\). Assume a compact set meets every
twisted orbit through \(\overline S\). This last hypothesis makes the
order bound of `GeometricMultiplierOrderStatement` applicable to every
piece. For example, it suffices that the closure be contained in a finite
union of twisted orbits.

The assertion gives \(\delta=\sum_{x\in s}\epsilon_x\), where
\(\epsilon_x\) is supported on \(S\cap Nx\) and belongs to the complex
linear span of the character multiples of \(\delta\). If \(\delta\) is
geometric then so is each \(\epsilon_x\). Here a character multiple
evaluates on a projected test \(f\) by applying \(\delta\) to the projection
of \(\chi f\). We use smooth group characters invariant under twisted
conjugation, hence affine characters normalized at the chart origin in
the terminology preceding V.2.1 (8), p. 496. Scalar multiples are already
allowed by taking the span.

This formulation separates the finite support and compactness hypotheses
from the recovery argument. In particular, any subspace containing the
character multiples contains each piece, as required for the use of (8)
in the proof of (6).
