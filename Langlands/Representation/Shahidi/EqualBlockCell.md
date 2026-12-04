# The signed Weyl representative in equal blocks

Over a commutative ring, use two blocks of the same size `r`.
`signedBlockWeyl` is the product of the upper radical at `−I`, the lower
radical at `I`, and the upper radical at `−I`. Its
block matrix has off-diagonal entries `−I` and `I` and has zero diagonal
blocks. The signed swap conjugates `diag(a,b)` to `diag(b,a)`. After right
multiplication by the upper radical with coordinate `X`, its bottom-right
block is `X`.

The diagonal group conjugates the upper coordinate by `X ↦ a X b⁻¹` and the
lower by `X ↦ b X a⁻¹`. These identities use reindexing along `finSumFinEquiv`
and ordinary block multiplication. For `r > 0`, both coordinate maps take
values in the respective radicals of `Shahidi.twoBlocks`. These are the linear
coordinate identities underlying
the signed representative of Kaplan–Lapid–Zou (2023), §6.3, p. 1076, and the
projection to the linear group of their Lemma 6.8(2), equation (6.9), p. 1077.

The upper and lower coordinates parametrize their respective radicals. Comparing the
bottom-right block in the translated upper chart with the lower chart gives
`exists_gl_of_signedBlockWeyl_mul_upper_eq_parabolic_mul_lower`. The
bottom-right block in a parabolic times lower-radical product equals the
second diagonal block of the parabolic factor and is therefore invertible.

The rectangular lower-coordinate identities are `OpenCell.lower_add` and `OpenCell.lower_inv`. [Geometry of the two-block open cell](OpenCellGeometry.md)
