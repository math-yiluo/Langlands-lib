# The valuation apartment with its split pinning origin

`SplitPinning.chevalleyApartment` and `SplitPinning.chevalleyApartmentOrigin`
implement the split valuation and its equipollence class on the torus of
an actual split pinning. Kaletha and Prasad describe this construction in
*Bruhat–Tits Theory: A New Approach* (2023), Lemma 6.1.1 and Definitions
6.1.9 and 6.1.15, printed pp. 198, 202 and 204 (PDF pp. 229, 233 and 235).
Construction 6.1.21, printed pp. 207–208 (PDF pp. 238–239), uses this split
point for quasi-split descent. The retained book is
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

The inputs are a Chevalley model of the actual based root datum of the
pinning and a real additive valuation `ω : AddValuation k (WithTop ℝ)`
whose range has at least three elements. A further input is a real function
`order` on `kˣ` that agrees with `ω` on units. The range condition
excludes the trivial valuation. With the trivial valuation, the
coordinate formula below takes only the values `0` and `∞` on each root
group, which violates axiom (V0) of KP Definition 6.1.2. For a nontrivial
field valuation the values at `0`, at `1` and at a unit of nonzero
valuation are three distinct elements of the range. The condition therefore
holds automatically for a nontrivially valued field, in particular for a
nontrivial discrete valuation. These are the inputs of
`ChevalleyRootFamily.apartmentData`. The compatible,
normalizer-stable valuation class of the model is transported through
`SplitPinning.chevalleyIso`. The comparison identifies the two based root
data and the chosen simple Lie vectors. The origin is the transport of the
model's unshifted Chevalley root function family. The ambient apartment has
the reduced translation space used by `KPApartmentData`.

`chevalleyApartmentOrigin_value` computes the value on each actual root
coordinate by transporting it back to the model. The value is the field
valuation of the parameter. For a simple root the transported coordinate
map agrees with any normalized map for the same pinning, giving
`chevalleyApartmentOrigin_normalizedRootValue`.
