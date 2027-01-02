# Multiplicity on the endoscopic data

This is an indexing criterion for the unipotent rows in the summation
of James Arthur, *A stable trace formula II. Global descent formulas*,
§6 (6.6)–(6.9), pp. 79–82. It uses the stable labels at individual
representatives in the recursion of *A stable trace formula I. General
expansions*, (7.3), p. 94, and the extension diagrams for II (2.2).

`DatumMap` assigns each proper representative and the distinguished
option either a parameter $j$ or no parameter. It covers all $j$. A
matched datum must have compatible dual data (`DatumWeight`) and a
bijection between its `Visible` labels and the unipotent indices of $j$.
The corresponding stable labels must be related by the paired test
relation. Toral images are required for the proper transfers.

`correspondence` constructs the full source correspondence. It reads the
representative and visible label, applies the map on representatives,
and then applies the label bijection. Compatibility of the weights is
checked once per representative. The stable comparison uses `read_label`.

`fibreEquiv` shows that for fixed $(j,u)$ the projection to the
representative gives an equivalence

\[
  \{i : \operatorname{target}(i)=(j,u)\}
  \simeq \{e : \operatorname{rep}(e)=j\}.
\]

Indeed, for each $e$ over $j$ the inverse label bijection selects a
unique visible label over $u$. The bijection `visibleEquiv` recovers the
source occurrence, retaining the image coordinate. Thus the multiplicity
is independent of $u$.

For matching test transfers, `value` applies a given evaluation to the
ordinary coordinates of the test transfer entry. `transfer` rewrites
these entries as transfers of the actual extended images, then uses the
fibre equivalence to replace the order of the datum fibre by the order
of the source fibre. This requires vanishing for unassigned data and
the parameter factor divided by the datum multiplicity for assigned data.
`transfer_of_injective` removes the division when there is a unique datum
above every parameter. These deductions do not construct the map on
representatives or prove the individual transfer identities.
