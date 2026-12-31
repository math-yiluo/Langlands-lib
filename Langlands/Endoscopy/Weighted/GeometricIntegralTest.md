# The geometric integral test on a restricted product

For a local orbit list, `GeometricTest` records a predicate at the full
integral level. It is Frobenius invariant and pulls back to the given test at
the fixed level. Centralizer invariance follows by applying this pullback
identity at a representative and its translate, then using stability of the
original test.

For a rational chart suppose its lattice is invariant under the full integral
subgroup and that applying the chart Frobenius preserves and reflects lattice
membership. The test in `RationalChart.geometricTest` asks whether the inverse
translate of the base point belongs to the lattice. A change of representative
acts on the inverse translate by an integral element, so the test is independent
of this choice and restricts to the original test. Frobenius compatibility of
the action and fixedness of the base point give the other invariance.

At the full adelic level, `geometricLocalize` takes the coset of the local
component. Its formula on any representative follows from the componentwise
description of the product level. Applying each local test to this component
and taking the conjunction gives `OrbitFamily.geometricIntegral`. The component
formula proves its pullback identity with the restricted product test, its
invariance under centralizer translation, and its Frobenius invariance.

Independently, if each local Frobenius is bijective and reflects integral
membership, the componentwise preimages of an adele are integral almost
everywhere. Thus adelic Frobenius is bijective and reflects membership in the
product level. By the quotient criterion of `GeometricTruncation`, this yields
`restricted_frobCoset_bijective`.
