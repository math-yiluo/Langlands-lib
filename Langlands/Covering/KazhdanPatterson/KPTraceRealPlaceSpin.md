# Spin coordinates at a real place

Let `C : KPTraceCoverData hζ r c` have degree two and let `hw` assert that
an infinite place of the number field is real. `KPTraceCoverData.realLinearModel`
is the topological group isomorphism from the linear group at that place to
$\mathrm{GL}_r(\mathbb R)$ induced by the real embedding. The map
`C.realPlaceSpinIso hw` is a topological group isomorphism from the place
extension with its given topology to the extension of `realSpinKPCocycle r c`
with `realSpinKPTopology r c`. It covers `realLinearModel hw r` and acts on
central coefficients by `realPlaceRootsEquiv hζ hw`.

The algebraic construction follows the real-place comparison in
`KPNumberFieldInfiniteTopologies`. The real quadratic Hilbert symbol agrees
with the Weil pairing under the field and coefficient isomorphisms. The
quotient of the two Steinberg characters is trivial on defects and therefore
on the Steinberg kernel. Remove the level normalization by its cochain,
transport the pushout, and use the identification with the spin cocycle in
`RealKPSpinPullback`. Both projection and coefficient formulas follow from
the cocycle maps.

For continuity use `continuous_lift_of_isLocalHomeomorph` in each direction.
The projection kernels are central of exponent dividing two. Small squares
fill a neighborhood of the identity on the arithmetic cover by
`powerMapOpenAtOne_place`, and on the spin cover by transport from the real
linear group through its locally homeomorphic projection. This argument
applies to the topology specified in `C`.
