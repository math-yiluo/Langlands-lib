# Matching torus points from Lie splitting data

`LieTorusTwist.Coordinates` records a splitting of the centralizer torus and
an equivariant identification of its cocharacter lattice over the splitting
field. It can be supplied before choosing the orbit character. `tate`
transports the fixed parameter along the identification and uses the
positive descended Tate pairing. `tate_eq` also identifies this character
from values of a geometric dual point on the extended cocharacters.

Let `p` give a Lie splitting with stabilizer isomorphism `p.e`.
`point` realizes prescribed character values as a geometric stabilizer
element using the inverse torus chart and the inverse of `p.e`. The source
has the pinned Galois action. `correctPoint` precomposes by the pinned
weight action times the inverse matching weight action. This is the inverse
of the Weyl correction. Applying it after the pinned action cancels the
pinned weights. The remaining action is precisely the one on the matching
torus, giving `point_correct` by equivariance of the chart and `p.e`.

`pin` conjugates `point` by the splitting element `p.g`. Assume the
Springer representative `p.n` realizes the indicated Weyl correction by
conjugation. For each Galois element σ, the splitting condition puts
`p.n σ * (p.g⁻¹ * (σ • p.g))` in the stabilizer, since its coroot factor
already belongs to it. This product commutes with every stabilizer element
because `p.e` takes values in a commutative group. `pin_smul` combines
this commutation with `point_correct` to prove equivariance of `pin`.

Assume also that torus points trivial on all roots are central and the
centre fixes the chosen vector. The conjugation by `p.g` fixes such points,
so the two charts agree on the centre. `matchingChart` then supplies the
full matching chart for any orbit factor whose stabilizer isomorphism is
`p.e`.
