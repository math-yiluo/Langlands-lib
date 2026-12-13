# Irreducibility of a product of genuine lifts

`Langlands.KazhdanPatterson.KPMeticProductIrreducibilityStatement` isolates
the product irreducibility needed for local metic lifting.

Use the local cover family of `KPInducedProductLiftStatement` over a
nonarchimedean local field `F` of characteristic zero containing a primitive
`n`-th root of unity, with `n > 0`. The pairing is the arithmetic Hilbert
pairing or its inverse. Each rank has a central Steinberg kernel and a
coefficient homomorphism taking all defects to the inverse pairing. Use any
integer determinant twist, local splitting data in each rank and faithful
complex character of the coefficient group.

Take a positive total rank and a nonempty block shape. For each block take
an irreducible essentially square-integrable linear representation `ρ i`
with scalar character trivial on `μ_n(F)`. Take a matching genuine smooth
representation `πt i` that is irreducible, essentially square-integrable
modulo the centre for each quotient Haar measure, and satisfies
`IsKPCharacterLift` with `ρ i`. Let `P` be any `IsKPInducedProduct` of the
`πt i` at a covered central character `ω`. If an irreducible `π` is equivalent
to the normalized linear induction of the `ρ i`, the assertion is that `P`
is irreducible.

This is an internal question suggested by the hypotheses of
`KPInducedProductLiftStatement`. The square-integrable correspondence supplies
matching blocks, and product compatibility requires irreducibility on both
sides. `KPUnlinkedProductIrreducibilityStatement` gives a criterion on the
cover side in terms of weak linkage of segments. Applying that criterion here
would require relating weak linkage to linkage of linear segments. The
assertion makes no temperedness assumption on the full product and does not
assert existence of the factors or their product. This module gives the
statement only.
