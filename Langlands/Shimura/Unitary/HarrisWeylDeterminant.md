# The real transverse adjoint determinant on the Harris unitary group

`harrisUnitaryAdjointDefect` is the adjoint action minus the identity on the real unitary Lie algebra. At placewise regular semisimple points its kernel and image are complementary. Disjointness follows by checking the complex matrix components, and the rank-nullity identity gives the complementary dimensions.

`HarrisWeylDeterminantStatement` compares the real determinant with the product of the ordinary Weyl discriminants of the complex matrix components. The centralizer projection on the real form agrees with the placewise complex projections. The real map that is the identity on the centralizer and the negative adjoint defect on the image therefore extends to the product of the complex Weyl differential maps. Taking the determinant gives the formula.

`harrisUnitaryLieModelAd_det` computes the determinant of full adjoint conjugation as one. In each complex component the determinants of left and right multiplication cancel, and extension from the real form preserves the determinant.
