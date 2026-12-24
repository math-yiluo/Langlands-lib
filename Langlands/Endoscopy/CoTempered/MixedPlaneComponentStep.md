# A split-plane packet step with component temperedness

This conditional construction implements the two products of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.1
and Lemma 7.6.2, pp. 134–136, for the split inner plane in case (c) at
bottom length two. The Jacquet enlargement uses the even predecessor of
Theorem C.4.4(2). The construction keeps the restricted temperedness
hypothesis of `MixedComponentSelect.FamilyInput` throughout.

## Comparing at the selected occurrence

`MixedPlane.ComponentBranchLemmas` collects the Jacquet, product, parameter
and general linear operator hypotheses. `ComponentTable.branch` uses
injectivity of the Weil basis to compare labels on equal cuspidal lines.
The ambient duality and the table map identify the image of the selected
occurrence with the endpoint of the second product. The added length is
one, strictly below the bottom length, so the product calculation gives
the negative embedding needed by `ComponentTable.same`.

Triviality on the second factor identifies the Weil–Deligne restriction
with the ordinary Weil restriction for the marked line. The proof obtains
the hatted family and transports the mixed block shape and the singleton
sign along the dimension and representation equalities. The general
linear operator calculation gives the normalizations for `same`.

## From realized multiplicities to the mixed equation

`ComponentRow` records the two standard module comparisons, detection by
tempered parameters, induction and reordering for a fixed torus weight.
`ComponentRow.models` constructs the inner plane using the split binary
packet, the good line and temperedness of the diagonal members.
`ComponentApplication` fixes a selection, order and table. Its
`AtComponentOrder` supplies the refined analytic data, the second product
and the comparison factors at each preparation of that order.
`ComponentApplication.ofResult` uses a selection table result at bottom
and top length two to obtain the missing-block vanishing and the table.

`ComponentApplication.mixed` counts the labels at the blockless base to
deduce emptiness of the replacement base. `ComponentOrder.prepare` then
gives the first product and the marked member using the embedding and
member hypotheses of `ComponentStepLemmas`. The tempered pair gives the
inducing packet for `starRefined`. The branch calculation uses the same
member as the refined paths. Applying `MixedPlaneLift.mixed` yields the
strict degree inequality and `StarPacketMixed`, hence the equation.

`Conditions.ComponentRows` asks for such rows at one weight for both
realized multiplicity counts. Under these row hypotheses, the component
step lemmas, case (c), bottom length two, the packet input and a block
trace catalog, `Conditions.mixedComponent` obtains the two counts from
the packet input and applies the preceding argument. The construction
assumes the rows and the local comparison results they use.
