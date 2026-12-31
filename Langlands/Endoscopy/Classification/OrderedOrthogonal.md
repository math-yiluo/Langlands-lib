# Standard cuts for the full even orthogonal operator

`OrderedOrthogonalStatement` is a comparison of two descriptions of a
single component character. Its purpose is to supply `Models.Induction`
in [OrderedAubert](OrderedAubert.md) when the table group at an ordered
key has kind `evenO`. Either of the two factor keys can also have this
kind, in which case the representative used there is zero.

The mathematical inputs for the formulation are the alternating sum
over invariant parabolics in Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–948,
and the component operators of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §4.4 and Appendix B, §§B.4–B.5. The comparison of
the particular Lean coordinates is internal. The model is the one
specified by [LocalOrthogonalAubert](LocalOrthogonalAubert.md) and
[LocalIndexTwoAubert](LocalIndexTwoAubert.md).

Fix geometric operators on the packet table and cuts on the acting
subgroup at a key and representative. `OrthogonalCuts` prescribes the
following data.

* In positive degree on the identity component, `InnerCuts` identifies
  the acting subgroup with the identity subgroup. The cuts are indexed
  bijectively by subsets $I$ of the removed roots of the extension chart.
  Their parabolic, Levi and radical are those of the chart. The exponent
  is $z+|I|$, with $z$ the chart's split center rank.
* In positive degree on the outside component, `OuterCuts` requires
  the acting subgroup to contain every group element and the full group
  to be nonarchimedean. The index set now corresponds bijectively to
  invariant $I$. Each full parabolic has a Levi containing the chosen
  outside involution and a radical contained in the identity subgroup.
  Intersecting the three subgroups with the identity subgroup gives the
  chart's three subgroups at $I$. Pulling them back from the full group
  gives the cut. The exponent is $z_\epsilon$ plus the number of orbits
  on $I$ under the root involution.
* In degree zero the identity component has one cut of rank zero.
  The trivial group of the endpoint has no outside points, so on the
  outside component there is no condition on the cuts.

Under these hypotheses the selected model distribution on each
irreducible agrees, on every test supported on the selected component,
with `Cuts.alternating`. The latter uses the normalized Jacquet and
induction functors and the restriction of the table's test measure as in
[LeviCharacter](LeviCharacter.md). The statement leaves the construction
of the geometric operators and the subgroup identifications as inputs.
