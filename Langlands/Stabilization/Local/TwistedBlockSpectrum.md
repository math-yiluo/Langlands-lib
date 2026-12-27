# Weighted characters with coroot denominators

`TwistedBlockSpectrumStatement` gives a sufficient condition for the
weighted character input to [ordinary compact theta](TwistedThetaSpectrum.md).
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.8, proof of (1)–(2) on p. 952, uses smoothness on
the imaginary torus and a rational continuation of the weighted
character. The polar factors are those of VIII.1.2, p. 936.

Fix a level \(l\) of `CharacterTower`, an identification of its
height image with a full lattice \(\Lambda\), and a family of
coroot directions \(r\). For each higher level \(g\), use the
dual change of coordinates from the common imaginary torus to
the one used for the pair \(l,g\). Assume each resulting family
of weighted distributions is a finite complex linear combination
of `blockCharacters` on the rational points at \(g\). The scalar
coefficients are independent of the parameter and of the test.

## Conditions on a block realization

`TraceBlocks` uses the induced action, including its origin, of
[weighted character theory](WeightedPadic/WeightedCharacter.md).
On each compact set its dependence on the twist is polynomial
with a common finite set of frequencies. The blocks cover every
finite-dimensional subspace. They have compatible chamber weights
on a dense set in the imaginary torus and denominators nonzero
everywhere on that torus. Use the ambient Haar measure of the
source space. Membership in `blockCharacters` requires agreement
with the weighted trace for every global operator realizing these
block weights.

The extra algebraic input `ClearsByCoroots` concerns only the
block denominator \(d\). Write \(\mathcal L(d)\) for its Laurent
polynomial on the complex torus. There must be a Laurent polynomial
\(q\) and a list of allowed factors such that
\[
  \prod_j (e^{\langle\lambda,x_j\rangle}-c_j)
        =\mathcal L(d)(\lambda)q(\lambda).
\]
The \(x_j\) are nonzero lattice points on the given coroot rays.
Repetitions are allowed. No factorization theorem for arbitrary
intertwining operators is asserted.

## Conclusion

Assume the two results `IntegratedPolynomialStatement` and
`WeightedCharacterStatement` of the nonarchimedean weighted
character theory. [Polynomial integration](WeightedPadic/IntegratedPolynomial.md)
supplies uniform finite compression. The weighted character theorem
then supplies a unique global weight, so the condition on global
operators determines the trace. For each test, polynomial integration
also gives smoothness and a quotient of phase polynomials. Extending
the quotient with the block denominator and clearing it by the
displayed factors gives the continuation in `CharacterTower.Rational`.
The regularity requirement is imposed off the zero set of the
clearing product, as in [coroot rationality](Schwartz/Rationality.md).
