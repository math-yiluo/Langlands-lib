# Composition after translating the source and target

This is an algebraic step in the nonarchimedean factorization of AGIKMS v3, §2.3, p. 41. It applies to arbitrary composable standard maps in a common Levi model, including regular values obtained by continuation. It keeps the positive half modulus in the change of representative.

Use lifts `a`, `b`, `w` for the first, second and composite maps, with `p : LiftProduct a b w`. Take a representation on the middle Levi identified with the translate by `a` of the original inducing representation. Let the three operators at that Levi have respective scales `c₁`, `c₂`, `c`. Assume `c = c₁ * c₂` and that the third unscaled operator is the second composed with the first.

`LiftProduct.returnStandard_comp` proves that the returned total operator equals the composite of the returned factors followed by the map induced by `p.align`. The intermediate identification cancels its inverse by evaluation on sections. The second operator has a trivial source lift with discrepancy one. Evaluation of the final translation on both sides leaves the same correction at the inverse central discrepancy of `p`. Linearity moves the two scalar factors together.

`CompactModel.secondStandard` is the returned second operator for a rational Weyl lift. In `CompactModel.returnStandard_comp` the scale of each lift is the mass of the integer ring raised to its inversion dimension. Additivity of those dimensions gives multiplicativity by the power law.
