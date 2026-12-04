# Fourier transform of the zero-extended unit on the punctured target

Throughout, `k` is a finite field, `ℓ` is a prime different from the
characteristic of `k`, the coefficients are `E = Q̄ℓ` (in Lean, the ring object
`Profinite.padicAlgClRingObj ℓ` and the field `PadicAlgCl ℓ`), and
`ψ : k → E^×` is a nontrivial additive character, `ψ ≠ 1`. This is the
standing convention of Laumon (1987), (0.2), printed p. 134. The Fourier
transform is the rank-one transform of Définition (1.2.1.1), printed p. 141,
with kernel the Artin–Schreier sheaf of `ψ` and normalizing shift `[1]`.

The proof of Laumon (1987), Proposition (2.5.3.1)(i), printed pp. 165–167,
starts on p. 166 from two global formulas: the transform of the constant unit
on the affine line is the skyscraper at the dual origin with twist `(−1)` and
shift `[−1]`, and the transform of the punctual unit at the source origin is
the unit of the dual line shifted by `[1]`. This module derives from them the
transform of the zero extension of the unit from `𝔾_m`, restricted to the
punctured dual line. It uses the open–closed triangle for the constant
complex on the affine line, split at the origin. Its first term is the
extension by zero of the unit from `𝔾_m`, its middle term is the unit, and its
last term is the punctual unit at zero. Laumon's proof then restricts this
transform to the generic point at dual infinity to compute the local term.

`mapTriangle_mem_distTriang_of_isTriangulated` is a general fact: a
triangulated functor sends distinguished triangles to distinguished
triangles. Here the shift commutation is the one carried by the given
triangulation hypothesis. This lets the tensor factor of the transform use
the shift commutation in `isTriangulated_boundedConstructible_tensorRight`.

`nonempty_arithmeticFourier_zeroExtendedUnit_puncturedIso` takes the
hypothesis `hψ : ψ ≠ 1`. It applies, factor by factor, the five functors whose
composite is the arithmetic Fourier transform followed by restriction to
`𝔾_m`: pullback along the first projection, tensor product with the Fourier
kernel, compactly supported direct image along the second projection, the
shift `[1]` and restriction to `𝔾_m`. Each is triangulated, so the image of the
open–closed triangle is distinguished. Its middle term, the transform of the
constant unit restricted to `𝔾_m`, vanishes by
`isZero_arithmeticFourier_constant_punctured`, which is applied with
`hψ : ψ ≠ 1`. So the connecting map of the image triangle is invertible. The
punctual Fourier formula `arithmeticFourierPunctualIso` identifies the source
of that map with the unit shifted by `[1]`. The unit isomorphisms of the
pullbacks identify its target with the shifted transform of the zero extension
of the unit. The shift is fully faithful, which gives an unshifted isomorphism
with the unit on `𝔾_m`.

The hypothesis `ψ ≠ 1` is essential. For `ψ = 1` the kernel is constant, and
the geometric fibre of the transform of the zero extension at a point of `𝔾_m`
is `RΓ_c(𝔾_m, E)[1]`. Its degree-one cohomology is `H_c²(𝔾_m, E) ≅ E(−1)`,
which is nonzero, while the unit has zero cohomology in degree one.

`arithmeticFourier_zeroExtendedUnit_puncturedIso`, with the same hypotheses
including `ψ ≠ 1`, is an isomorphism chosen from this existence statement. It is
not canonical: it depends on the connecting map of the open–closed triangle
and on the trivialization in the punctual formula.
