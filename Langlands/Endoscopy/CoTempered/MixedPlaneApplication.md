# The two products at the split plane

This is a derived step in the mixed case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§7.6, proof of Lemma 7.6.1, p. 134. It treats the branch of
`MixedPlane.Conditions.Rows` in which the base multiset is empty and the
bottom length is two. It uses the identity involution on the ordinary
coordinates of `MixedScalar.Coordinates`.

`AtOrder` requires a refined analytic model, a second Jacquet product
and comparison factors for each prepared realization whose selection is
the one used in the first product. The models may depend on that
realization. `Application` fixes the comparison and the family table for
all these realizations. It also retains the standard module existence
inputs, one ordered first product and vanishing at absent blocks.

`Application.member` uses the singleton base and the two multiplicity-one
fibers to identify the selection of an arbitrary auxiliary member with the
chosen one. The empty base and bottom length two imply temperedness on the
original side by `Conditions.temperedPair`. Its `diagram` lemma applies the
refined model to get both paths for the paired intertwiner. The table,
second product and factors then give `AtMember`.

`Conditions.rows_of_application` assumes such data for one row of the
prescribed weight at each pair of realized counts. It uses the catalog and
the first product to build the inducing source via `SelectedOrder.source`,
then applies `Application.member` at every auxiliary member. The weight
and both count systems remain unchanged.

`Application.ofResult` constructs the table and the vanishing field from
a result of `MixedSelectionTable` and its extension data. With both lengths
equal to two, `ExtensionData.table` applies using just the bottom models
on the enlarged rows. This construction assumes the selection, boundedness
and projection statements, the table system and the extension data. The
existence inputs, first product and hypotheses of `AtOrder` are also inputs.
