# The arithmetic Fourier fibre at the origin

Let \(k\) be a finite field, \(\ell\) a prime different from the
characteristic of \(k\), and \(\psi\) an additive character of \(k\)
with values in the algebraic closure of \(\mathbf Q_\ell\); the
character may be trivial.

The fibre of the second projection of the affine plane at the rational
origin is the original affine line. On that fibre the first projection
is the identity and the pairing is zero. Pullback of the
Artin–Schreier kernel of the pairing is therefore the unit in degree
zero.

Compact-support base change followed by the Fourier shift gives
`arithmeticFourierOriginFibreIso`: for every bounded constructible
complex \(K\) on the affine line over \(k\), the restriction of the
arithmetic Fourier transform of \(K\) to the origin is isomorphic, over
\(\operatorname{Spec} k\), to the compact cohomology of \(K\) shifted
by one. The transform is the rank-one case of Laumon 1987,
Définition (1.2.1.1), p. 141.

Separately, for every field \(k\), `isCompl_fourierOrigin_punctured`
states that the image of the origin and the image of the punctured
open are complementary subsets of the affine line. The origin and the
punctured line thus form a closed–open pair. This module proves
nothing further about the pair. In particular a complex on the line is
not determined by its two restrictions alone: the localization triangle
also involves an attaching morphism. When the restriction to the origin
vanishes, that triangle identifies a complex with the extension by zero
of its restriction to the punctured open.
