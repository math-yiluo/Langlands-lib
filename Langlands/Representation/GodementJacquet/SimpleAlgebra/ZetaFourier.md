# Reduced trace Fourier transform on a simple algebra

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaFourier`
uses the bilinear pairing `reducedTracePairing` given by `tr(L_(x y)) / n`, where
`L` denotes left multiplication. For a finite-dimensional semisimple algebra
over a field of characteristic zero and `n > 0`, this is a symmetric,
nondegenerate conjugation-invariant pairing. It is the regular trace pairing
scaled by a nonzero constant.

## Fourier transform

Over a nonarchimedean local field of characteristic zero, give the algebra
its module topology and Borel σ-algebra. Then `simpleFourierSBOfDegree` is the
Schwartz–Bruhat transform for the bicharacter obtained by composing the
pairing with a nontrivial continuous unitary additive character of the field
(`UnitaryAdditiveCharacter`). Its function is the published `simpleFourier`
for the given regular additive Haar measure, with arbitrary normalization.
The transform is surjective because its square reflects the argument and
multiplies by a nonzero constant. The preimage of a test is computed by
reflecting it, transforming, and dividing by that constant.

For two Schwartz–Bruhat tests the Fourier operator can be exchanged between the
two factors of their bilinear integral. The proof applies Fubini to the product
of the tests with the additive character on the Cartesian product. This
integrand is continuous and compactly supported, and symmetry of the pairing
interchanges the two arguments of the character.

## Unit translations

For the units of a finite-dimensional simple p-adic algebra with its module
topology and Borel σ-algebra, additive Haar pushforward by right multiplication
has the same modulus as left multiplication. Indeed right
multiplication is left multiplication followed by conjugation by the inverse
unit, and conjugation preserves the trace pairing and the additive measure.
The Fourier transform of a left pullback is the right inverse pullback of
the transformed function times `simpleHaarDensity`. The formula with left
and right exchanged follows from cyclicity of the trace. Combining the
left-translation formula with bilinear exchange gives the translated integral
identity `integral_simpleFourier_cross` with its exact Jacobian.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, (3.1), printed p. 29, use the additive character
composed with the reduced trace of a product. In the proof of Proposition 5.6,
printed pp. 66–67, they exchange a Fourier transform between two factors and
relate the left and right translates by the reduced norm Jacobian. The
pairing and exchange above use the regular determinant convention of the
Library's zeta integrals.
