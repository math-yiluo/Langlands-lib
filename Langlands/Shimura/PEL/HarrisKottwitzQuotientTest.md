# The finite multiplier factor in the Harris quotient test

The positive real scalar needed to normalize a rational similitude is
the inverse square root of the finite idelic norm of its multiplier.
`finiteScale_diagonal` proves this using the product formula over
\(\mathbf Q\).

The ratio of the real and finite scalars is a homomorphism on
\(G(\mathbf R)\times G(\mathbf A_f)\). Its kernel consists of the
adelic points whose multiplier has idelic norm one. The continuous
group equivalence `adelicMultiplierNormOneContinuousEquiv` lifts a
pair \((g_1,k)\) in the split-centre quotient to
\((|\nu(k)|_f^{-1/2}g_1,k)\) and has inverse given by real
normalization. It takes the normalized rational diagonal to the full
rational diagonal by the product formula.

Composing the scale ratio with a character of the real centre gives
`adelicScaleCharacter`. It is trivial on the rational diagonal and
agrees with the given character on positive real scalars with finite
component one. Multiplying by its inverse preserves rational
invariance and converts scalar covariance into invariance.
`scaleTwist_product_test` computes the resulting test by restricting the
real factor to the norm-one slice and weighting the finite factor.

On the conjugacy orbit of a rational point in the quotient,
`orbitTest_eq_mul_finiteWeightedTest` writes the orbital test as the
product of the restriction of the real test to the real norm-one slice
and the finite test weighted by the central character at this scalar.
The multiplier character is constant on conjugacy classes, and the
equivariance of the real test supplies the central character factor.
The finite scalar is locally constant because the finite norm is one
on the open subgroup of integral ideles. Multiplication by its
central character preserves local constancy and the support of the
finite test.

`finiteWeightedTest_smul_realAction` checks the same normalization on
the spectral action. The scalar in the norm-one adelic representative
acts through the inverse central character, which cancels the finite
test weight.

This is the comparison of test functions on the positive split-centre
quotient used in Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §4, p. 660.
The source identifier is `kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
