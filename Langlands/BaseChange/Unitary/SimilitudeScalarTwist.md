# Frobenius on the split form of a unitary similitude group

Let \(E/F\) be an unramified quadratic extension of nonarchimedean local fields and
\(\breve F\) the completion of the maximal unramified extension, with arithmetic
Frobenius \(\phi\). The unitary similitude group of a Hermitian form with matrix
\(J\) consists of pairs \((g,\nu)\) with \({}^t\bar g J g=\nu J\). Over \(\breve F\)
the algebra \(E\otimes_F\breve F\) splits as \(\breve F\times\breve F\), and the
projection to the first factor identifies the group with
\(\mathrm{GL}_n\times\mathrm{GL}_1\), the second factor being recovered as
\(\nu J(g^{-1})^tJ^{-1}\) up to the convention for \(J\). The Frobenius of
\(E\otimes\breve F\) exchanges the factors, so in these coordinates it reads
\[
(g,a)\longmapsto\bigl(\phi(a)\,J\,\phi(g)^{-t}J^{-1},\ \phi(a)\bigr).
\]
This file defines this automorphism and proves the Lang surjectivity needed in the
conditions of R. E. Kottwitz, *Base change for unit elements of Hecke algebras*,
Compositio Math. 60 (1986), §1, printed p. 240
(`kottwitz-1986-base-change-unit-elements`).

## Definitions

- `scalarTwistAut τ ρ`: for automorphisms \(\tau\) of \(\mathrm{GL}_n(R)\) and
  \(\rho\) of \(R^\times\), the automorphism \((g,a)\mapsto(\rho(a)\tau(g),\rho(a))\)
  of \(\mathrm{GL}_n(R)\times R^\times\), the unit acting as a scalar matrix.
- `hermitianSimilitudeAut φ J`: the case \(\tau(g)=J\phi(g)^{-t}J^{-1}\) and
  \(\rho=\phi\) on units, for a ring automorphism \(\phi\) of a commutative ring \(R\).
- `CompletedSimilitudeAmbient F n` and `IntegralSimilitudeAmbient F n`: the groups
  \(\mathrm{GL}_n\times\mathrm{GL}_1\) over the fraction field of the completed
  maximal unramified integers `Integers F` and over `Integers F`.
- `completedSimilitudeFrobenius F n J` and `integralSimilitudeFrobenius F n J`:
  `hermitianSimilitudeAut` for arithmetic Frobenius
  (`fractionArithmeticFrobenius F`, `arithmeticFrobenius F`), with the image of
  \(J\) in the completed case; `similitudeIntegralMap F n` includes integral points
  into completed points.

## Statements

- `scalarTwistAut_pow_apply`: if \(\tau\) maps scalar matrices to scalar matrices,
  every power has the form \((g,a)\mapsto(s(a)\tau^m(g),\rho^m(a))\) for some map
  \(s\) of units.
- `langSurjective_scalarTwistAut_pow`: under the same hypothesis, surjectivity of the
  Lang maps of \(\tau^m\) and \(\rho^m\) gives surjectivity of the Lang map of the
  \(m\)-th power of the twist.
- `generalLinearCoeffAut_scalar`, `invTranspose_scalar`,
  `conjInverseTransposeCoeff_scalar`: the Hermitian twist sends the scalar \(u\) to
  the scalar \(\phi(u)^{-1}\).
- `hermitianSimilitudeAut_sq`: if \({}^t\phi(J)=J\), the square of the Hermitian
  similitude twist is \(\phi^2\) on both factors.
- `langSurjective_hermitianSimilitudeAut_pow`: Lang surjectivity for the \(m\)-th
  power from Lang surjectivity for the \(m\)-th power of the Hermitian twist on
  \(\mathrm{GL}_n\) and of \(\phi^m\) on \(\mathrm{GL}_1\).
- `hermitianSimilitudeAut_map`: a ring map compatible with the coefficient
  automorphisms intertwines the twists.
- `pow_apply_of_intertwining`, `mem_range_iff_of_intertwining`,
  `langSurjective_restrict_range`: for a homomorphism \(i\) with
  \(\sigma\circ i=i\circ\sigma_I\), the powers intertwine, the image of \(i\) is
  \(\sigma\)-stable, and Lang surjectivity for \(\sigma_I\) gives Lang surjectivity
  for \(\sigma\) on the image.
- `completedSimilitudeFrobenius_integralMap`, `completedSimilitudeFrobenius_sq`,
  `langSurjective_integralSimilitudeFrobenius_pow`: integral points intertwine the
  two Frobenius maps; when \({}^t\phi(J)=J\) the square of completed Frobenius is
  \(\phi^2\) on both factors, and every positive power of integral Frobenius has
  surjective Lang map.

## Proofs

Multiplicativity of `scalarTwistAut` uses that scalar matrices are central
(`GeneralLinearGroup.scalar_commute`). The shape of the powers is an induction: if
\(\tau(\text{scalar }u)=\text{scalar }v(u)\), the factor for \(m+1\) is
\(\rho^{m+1}(a)\,v(s(a))\). For Lang's equation with value \((y,b)\), choose \(c\)
with \(c^{-1}\rho^m(c)=b\), then \(x\) with \(x^{-1}\tau^m(x)=s(c)^{-1}y\); since
\(s(c)\) is central, \((x,c)^{-1}\sigma^m(x,c)=(s(c)\,x^{-1}\tau^m(x),\,b)=(y,b)\).

The Hermitian twist of a scalar is computed entrywise for \(\phi\); the inverse
transpose of the scalar \(u\) is the scalar \(u^{-1}\), and conjugation fixes
scalars. In the square, the scalar factors \(\phi^2(a)\) and \(\phi(\phi(a))^{-1}\)
cancel and the Hermitian twist squares to \(\phi^2\)
(`conjInverseTransposeFrobenius_sq`). Lang surjectivity for \(\phi^m\) on units is
transported from \(\mathrm{GL}_1\) along the determinant, which is surjective (on
scalar matrices) and commutes with the coefficient automorphism
(`RingHom.map_det`), via `langSurjective_of_intertwining`.

For the completed and integral instances, the transposition hypothesis passes to
the image of \(J\) through `completedGLFrobenius_integralMap`, intertwining is
`hermitianSimilitudeAut_map` with `fractionArithmeticFrobenius_algebraMap`, and the
Lang hypotheses are `langSurjective_hermitianTwist` for the Hermitian twist and
`langSurjective_generalLinear` with \(n=1\).
