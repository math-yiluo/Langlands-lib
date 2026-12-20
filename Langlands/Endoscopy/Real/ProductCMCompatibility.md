# The CM character and the correction on a local norm-one torus

In `Langlands.Endoscopy.Real.ProductGlobalization`, the construction of
`CM.globalize` prescribes a quadratic order character at the selected place
of a CM field. The correction in `CentralTests.correction` starts instead
with a character over the base. This module identifies the first character
with the pullback of the second along the quotient by the fixed elements,
for the two-element sign tests in the orthogonal case. This is a derived
compatibility for the product argument of Arthur, §6.3, pp. 328–329.

## The local plane

`CM.Axis.plane` uses the actual completion at the place fixed by CM
conjugation. Its involution is induced by the isomorphism of completions.
Transport along the equality of places gives equivariance for projection of
ideles and for insertion of a single local component. Applying conjugation
twice to an inserted unit proves involutivity. Projecting the diagonal
conjugation ratio of the chosen global element gives an anti-invariant
axis. Insertion also shows that fixed local units have even order.
Here units mean all nonzero elements of the local field.

`Plane.Norm.odd_factor` considers the base order composed with the norm.
This continuous homomorphism to the discrete integers kills the compact
kernel of the source order, since a finite subgroup of the integers is
trivial. Thus it is an integer multiple of the source order. On the image
of an element of base order one it gives two, by the norm of a scalar.
The source order of that image is even. Consequently the multiplier is
odd, which suffices for `orderCharacter_map` for any sign of square one.
The local axis therefore has norm of odd order on the base.

## The exponents and signs

`CM.exponents` uses an equivalence of the infinite places to assign the
initial half-weight at the distinguished place and the scaled half-weight
elsewhere. The halves are natural-number quotients as in `CentralTests.required`.
For an interpretation as exact angular weights on the complex coordinate
one needs even original weights. Reindexing the sum and isolating the
distinguished term gives `sum_exponents`. Evaluating `balanced_iff` at
the diagonal minus sign then gives `sign_eq`, since inversion fixes a sign.

`CM.globalize_balanced` assumes a CM field of torsion order two, `CM.Axis`,
a `Plane.Norm` to a base completion, the place equivalence, balance and a
sign test group for the chosen orthogonal index. It obtains a character
with all the properties in `CM.Realized`. On the selected completion its
value at each nonzero element equals the correction at the element divided
by its conjugate, by `sign_eq`, `orderCharacter_map` and `correction_ratio`.
The local correction restricts to the specified finite part on the test
group by `correction_restrict`. The theorem does not construct the fields
or the norm, or require that the place equivalence come from a field map.
