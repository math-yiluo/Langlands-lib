# The connected component factor for the Harris signatures

`harrisKottwitzComponentCount` proves `HarrisKottwitzComponentCountStatement`.
If \(n\geq 3\) or the totally real field has a second real place, then
`componentCount D.rationalInvolution` is one.

The proof uses `CentralSimpleUnitaryData.realMultiplier_positive`. The point
`normalized σ g` has multiplier of square one, so positivity forces its
multiplier to be one. The scalar in `scalarPoint_mul_normalized` belongs to the
centre. Consequently, \(g\) and its normalized point have the same image in
the quotient by the full real centre. The image of `exists_multiplierOne_curve`
under the quotient map is connected and joins that image to the identity.
Surjectivity of the quotient map then puts every point in the identity
component, and `Nat.card_eq_one_iff_exists` gives the component count.

This computes the component factor of \(N_\infty\) in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §3, printed p. 659, before Lemma 3.2. The real unitary
factors underlying the argument are described on printed p. 655.
The source identifier is `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
[Original article](https://doi.org/10.1007/BF02100620)
