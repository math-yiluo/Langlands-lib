# Restriction of upper unipotent matrices to an interval

The map `GeneralLinear.upperBlock` restricts an upper unitriangular matrix to a principal submatrix on a convex interval. In the product of two upper unitriangular matrices, an entry with row and column in that interval receives contributions only from indices between the row and column. The same restriction applied to the inverse supplies the inverse of the restricted matrix. These facts give a homomorphism of upper unipotent groups.

On an interval preserved by reversing the order of the coordinates, `GeneralLinear.upperBlock_revTwist` shows that this homomorphism commutes with the reverse conjugate inverse transpose. The identity follows by evaluating both sides entrywise and using that the interval embedding commutes with reversal.
