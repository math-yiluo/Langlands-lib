# Principal cosets and their centre orders

The change of principal model in `ArithmeticBranchTransport` uses the
extension cosets and the barred centre orders in the coefficient
`iLevi`. This module derives that part of the change from an identification
of the matrix presentations. It applies to the global extension data of
`GlobalExtensionOrbits`, where the product condition specifies the full
endoscopic group once its dual and the embedded Levi group are known.

`ExtensionMark.MatrixComparison` consists of a bicontinuous matrix group
isomorphism and a Weil group isomorphism whose product carries the ambient
L-group onto the other ambient L-group. The matrix map then carries the
dual group and its centre onto their counterparts. For any corresponding
subgroups of the product it also transports `ExtensionMark.fixed`. Indeed,
the product map respects the inclusion of the matrix factor, and an
isomorphism preserves and reflects commutation. Invariance of relative
index under injective maps gives `order_eq`.

`PrincipalModel.CosetTransport` requires this product map to carry the
embedded Levi group onto the other and assumes that the image of each
listed semisimple representative belongs to a listed target coset, with
every target coset reached. Since the centres correspond, one such
membership gives equality of the entire image coset with the target
coset. Taking direct images therefore gives an equivalence `move` between
the ranges of cosets. The image of the principal coset contains the
identity.

For `group_image`, multiplying a semisimple element by a central element
leaves its centralizer in the dual group unchanged. The matrix homeomorphism
carries the identity component of one centralizer to the other. These
components are the endoscopic dual groups by the datum axioms. Applying
the product condition for each extension proves the required equality of
full group images. Now `orders` follows from `order_eq`. This argument
compares existing lists and does not assert that a matrix isomorphism
alone transports the global cocycle conditions.
