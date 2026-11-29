# Values of the representative transport between actual fibers

`representativeTransport_eval` states the pointwise value of the
representative transport `representativeTransport` between two actual
fibers, at arbitrary unitary parameters `z` and `w`, for an equivalence `e`
of the twisted inducing objects. At each point of the product group, the
fiber value of the transported vector is the product coefficient transport
`productCoefficientLeviEquiv e` of the fiber value of the original vector.

The representative transport is the coefficient congruence of
`ActualConjugateLeviTensor` for the common Levi decomposition of the
dynamic parabolic presentation. The proof is the evaluation identity
`coefficientCongr_eval` for that decomposition, with the closed unipotent
radical and its unimodularity from `DynamicOppositeCanonicalScalar`.

The module states the identity for an arbitrary cocharacter, compact open
subgroup and parabolic presentation. Specializations, for example to a
conjugated cocharacter, then apply it as a term.
