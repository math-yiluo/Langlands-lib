# The two factors of the covering action

For the rank-two cover with datum `C`, `finiteCoverAction` integrates the
restriction of right translation to the finite adelic subgroup on the
whole automorphic $L^2$ space. The construction uses the norm preservation
of translations and strong continuity restricted to the subgroup. The
input is any integrable scalar function for its chosen Haar measure.

`jointCoverScale` compares the product of archimedean and finite subgroup
measures with the split product of the positive real and quotient measures.
It uses `coverHaarMeasure` as reference and includes the factor $1/n$.
`jointCoverScale_ne_zero` follows from nonvanishing of the two Haar
comparisons and the nonzero degree.

`jointCoverOperator.product` applies `Factors.split_operator` to the
factorization `kpJointFiniteData.cover_factors` of the full joint test.
Given continuity and compact support of that test and integrability of
the factors, the result is the scale times the composition of
`finiteCoverAction` for the finite covering tensor after `genuineArchKernel`
for the joint transfer. To identify the actions on a vector the proof uses
`coverAssembly_arch` and `coverAssembly_finite` for the two subgroup
inclusions and `kpTraceCoverSplit_apply` for the quotient action. The
identity holds on the full space before projection onto the discrete
spectrum or any finite level.
