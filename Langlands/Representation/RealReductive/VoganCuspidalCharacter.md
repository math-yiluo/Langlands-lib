# The compact character on the cuspidal inducing line

For a cuspidal presentation, the compact group of the theta-stable Levi is
identified with the compact Cartan inside the zero Levi by `localCartanEquiv`.
Indeed the normalizer is this Cartan, and all its elements are compact in the
zero Levi. By the compact subgroup image condition, the inclusion into the
ambient group identifies it with the original compact Cartan. The composite
`compactCartanEquiv` agrees with the compact component of `cuspidalMap` on
underlying group elements.

The character `cuspidalCharacter` is the product of the full nilradical
determinant and the character of the original input line in the presentation.
The compact twist condition expresses the ambient Cartan character as that
line character times the determinant on the noncompact nilradical. Factoring
the full determinant by `VoganThetaParabolic.det_nilAction` therefore gives
`cuspidalCharacter_eq`, the ambient Cartan character times the determinant
on the compact nilradical.

`cuspidalInput_group` proves the scalar action on the normalized determinant
twist by applying the coordinate on the given line. The normalized real shift
preserves the compact action. Thus `inputEquiv_group` gives the action in
coordinates on the actual inducing line. This calculation is the compact
character counterpart for `cuspidalInput` of the formula for `mixedCharacter`.
