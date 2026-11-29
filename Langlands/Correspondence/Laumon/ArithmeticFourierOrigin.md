# Arithmetic Fourier transform of the punctual unit

Let \(k\) be a finite field, \(\ell\) a prime different from the
characteristic of \(k\), and \(\psi\) an additive character of \(k\)
with values in the algebraic closure of \(\mathbf Q_\ell\); the
character may be trivial. All complexes below are bounded constructible
complexes over \(k\) itself, not over an algebraic closure, and all
functors are the arithmetic ones.

Let \(i_0\colon \operatorname{Spec} k \to \mathbb A^1_k\) be the
rational origin and let \(\mathbf 1\) be the monoidal unit. Under the
hypotheses above, `arithmeticFourierPunctualIso` is an isomorphism

\[
  \mathcal F_\psi(i_{0*}\mathbf 1) \;\cong\; \mathbf 1[1]
\]

on the dual affine line, where \(\mathcal F_\psi\) is
`boundedConstructibleArithmeticFourier`. The theorem
`arithmeticFourier_punctual` records that such an isomorphism exists.
This is the value at the origin of the first formula of Laumon 1987,
Théorème (1.4.2.1)(i), p. 149; the Lean file treats only the origin and
only unit coefficients.

The isomorphism is not canonical: its construction chooses a
trivialization of the restriction of the Fourier kernel to
\(\{0\}\times\mathbb A^1_k\), and a different choice changes the
isomorphism by an automorphism of the unit on that line.

## Construction

Write \(p_1, p_2\) for the two projections of the affine plane and
\(i\colon \mathbb A^1_k \to \mathbb A^2_k\) for the inclusion of
\(\{0\}\times\mathbb A^1_k\). The square formed by \(i\), the structure
morphism of the line, \(i_0\) and \(p_1\) is a pullback, and \(i_0\) and
\(i\) are proper.

1. Proper pushforward along \(i_0\) agrees with compact-support
   pushforward, and compact-support base change across the pullback
   square gives \(p_1^*i_{0*}\mathbf 1 \cong i_!\mathbf 1\).
2. The pairing vanishes on \(\{0\}\times\mathbb A^1_k\). The pullback
   along \(i\) of the Artin–Schreier kernel \(\mathcal L_\psi\) of the
   pairing is therefore the Artin–Schreier sheaf of the zero function,
   which is isomorphic to the unit because the order of \(k\) is
   invertible in the coefficients
   (`nonempty_iso_condensedArtinSchreierSheafOf_zero`). This is the
   chosen trivialization.
3. The projection formula for \(i\) gives
   \(i_!\mathbf 1\otimes\mathcal L_\psi \cong
   i_!(\mathbf 1\otimes i^*\mathcal L_\psi) \cong i_!\mathbf 1\).
4. Since \(i\) followed by \(p_2\) is the identity of the dual line,
   composition of compact-support pushforwards gives
   \(p_{2!}i_!\mathbf 1 \cong \mathbf 1\).

The shift by one in the definition of the Fourier transform gives the
stated target \(\mathbf 1[1]\).
