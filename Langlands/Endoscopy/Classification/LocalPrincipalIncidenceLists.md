# Weyl lists for chamber incidence over the base field

`PrincipalData.ChambersOver.scalar` constructs `ScalarClasses` for the
enlargement of the rows restricted by `ofRowsOver F`. It works over the
specified nonarchimedean local field \(F\). In addition to chamber incidence
and repleteness, the argument assumes Levi bifactor descent, the central
family assertion and the two instances of the chamber assertion.

Fix the levels, characters and eventual bound from `ChambersOver`. The
incidence label of an ambient row determines the finite lists for the Weyl
sum in the principal transfer calculation.

* If the label is absent, all lists are empty. Avoidance on both sides and
  separation of the ambient rows give the class covers by `OnRay.cover_empty`.
* For a label \(b_0\), the projected ordinary Levi is standard by `signs`.
  The countability and right invariance hypotheses for this Levi and the cut
  Levi allow `Deforms.row` to produce one row with the required factor
  equation and chamber correspondences. Put it in the list at \(b_0\)
  and use empty lists elsewhere.

In the second case every list index forces its label to be \(b_0\) and is
then the unique element of a singleton. `one_fibre` and `single_index`
show that the source and target maps out of the respective dependent sums
are bijections. `OnRay.cover` gives the source cover and the target cover
at \(b_0\). The other targets miss the chamber by incidence, so
`OnRay.cover_empty` applies. These lists work for every test point required
by the class covers at that power. The argument is conditional on the
incidence and deformation laws and does not derive them from packet data.
