# Full Haar formula for an ordinary outside word

`kpOrdinaryWordConvolution` proves `KPOrdinaryWordConvolutionStatement`.

`initialTest` separates the archimedean value from the finite tensor by
`kpJointFullLinearTest.tensor` with auxiliary level parameter one. At each
selected finite place the ordinary completion map gives the transported
Schwartz–Bruhat value. Elsewhere the integral subgroup agrees under this
map with the one in the restricted test. The finite product is therefore
zero when an outside indicator vanishes and is the selected product
otherwise. At infinity `kpTraceCompletion.infinite` identifies the
coordinates with `jointCoordinates`, which cancels its inverse in the
archimedean function.

`insertedTest` extends the finite factors by ones at infinity. They are one
on the levels at almost every place. The local updates therefore pass to
left convolutions by `kpTraceInsertWordAt.linear`. The archimedean
function is invariant under these translations. Pulling the resulting
identity back through `adelicHomeomorph` gives insertion on the group
scheme points.

`ordinaryIntegral` applies the word integration formula to the canonical
bounded right action. The local Haar measures are sigma-finite and the
local embeddings are continuous, so the inserted test is continuous and
compactly supported and its integral realizes the ordered product of
letters. The restricted operator has image fixed by the outside spherical
subgroups. Hence `ordinaryWordOperator.letters` converts that product into
the ordinary word with the factor `jointMomentScale`. The integral uses
full Haar measure throughout.
