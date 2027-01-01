# Conjugate-linear duality for the two Weil–Deligne pairs

This application of `Parameter.DeligneReflection` gives the
conjugate-linear equivalence to the dual used in the reflection of local
normalizing factors. It applies to every tempered nonarchimedean
parameter over the Weil subgroup of an extension of a p-adic field,
including parameters with nontrivial Deligne factor.

`ConjugatePairEquiv.geometric_of_tempered` takes the equivalence
from `DeligneReflection.of_tempered`. The identity
`DeligneReflection.weil` for `geometricNorm` is equivariance for the
contragredient Weil action. The identity
`DeligneReflection.monodromy` is equivariance for the negative dual
monodromy. Together these give an equivalence of the geometric pair
with its dual, conjugate-linear on the vector spaces.

`artinFactorPair` is the dual of `geometricPair`.
`ConjugatePairEquiv.artin_of_tempered` inverts the preceding
conjugate-linear equivalence and composes with the linear bidual
identification `PairAssembly.orient_neg` at `true`. This yields the
same conclusion for the Artin factor pair.
