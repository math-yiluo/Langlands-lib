# Field models for the ordered mixed comparison

`MixedAllField.AllFieldStatement` is an internal reduction for case (c) of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, especially the comparisons in
Lemmas 7.6.1 and 7.6.2. It relates the field models of a packet table to the
hypotheses of `MixedAllAlign` and `MixedAllCharts`. The formulation with a
catalog and a dimension attached to each Arthur class comes from the table
and field interfaces in `SwapCatalog` and `StarField`.

`Realization M` distinguishes two cases. Over the ground field the lift is
absent and the table has an ordinary catalog. For a quadratic extension the
lift is specified and the Weil catalog realizes the classes of `M.rep` for
that lift. `Ordered` records transfer towards GL and charts for an enumeration
of the source key's actual block multiset, with representatives from `M`.

Assume complete reducibility and `MixedAllCatalog.AllCatalogStatement`.
Given the charted change-of-keys result, a mixed component move and field
models with `Realization`, the first conclusion is `CommonTwist M.rep`.
The character pulled back from the catalog works for every entry. This
conclusion is available before assuming alignment of the factors.

For the second conclusion assume an Aubert family, a tensor catalog with
the indicated labels and lengths, good type for the distinguished GL block,
and alignment. Given a mixed expansion and a Weil family for the residual
blocks, `Data` supplies the field and duality identifications, the GL weights
computed in the model, the mixed block comparison, the hatted charts and
matching at the two marked labels, and the degree-zero comparison. At other
labels it supplies `Ordered` for each nonzero positive side and each nonzero
negative side whose target is outside the co-tempered range.

Under these hypotheses `MixedAllCharts.Data` is inhabited. The common
parity of the residual and GL blocks comes from their good types, using
trace comparison on the common field. The Weil family supplies the
constituent at the chain label. The common twisting character and the
catalog criterion account for the shapes and parities on the other sides.
The statement leaves the chart and matching hypotheses explicit and makes
no general co-temperedness assumption on the mixed parameter.
