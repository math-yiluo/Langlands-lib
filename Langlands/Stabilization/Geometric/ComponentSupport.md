# Support of products on a Levi component

In Arthur, *A stable trace formula III*, §§2–3, pp. 23–25 and 39–40,
the distinguished terms of (3.10)–(3.12′) occur at finite places where
the relative height projection is an isomorphism. This module derives a
support estimate for **function representatives** of such products on an
actual component of the global Levi. It works on the full product before
restriction to a height domain. It does not construct representatives of
orbital functions.

Fix a global family `R`, an index `i`, and a map `j` from that component
to the ambient group. `factorPoints` uses the corresponding localized
component. `splittingCoordinates` selects the indices of the finite product
which belong to `geometricPlaces`. `factorHeight` takes a point back along
the localization isomorphism and forms its full local p-adic height.

## Projected heights

For a distinguished factor `FiniteSupportBounds` asks for two facts.

* The intersection of the closed support with each full local height
  fibre is contained in a specified subgroup times a compact set, with
  the compact set allowed to depend on the fibre.
* Each support point can be translated by that subgroup to a support
  point with ambient local height in a common compact set.

`SupportBoundsAt` expresses these requirements for a place of the number
field, excluding infinite places. Take a real linear projection `p` of
the global height space into a finite-dimensional Hausdorff real
topological vector space. Suppose its restriction to the relative space
is injective and it kills the global heights of the translating subgroups.

`FiniteSupportBounds.projected` applies `finite_jointHeight` to the
product of a given compact set of projected heights and the compact set
of ambient heights. Translation preserves the first coordinate by
`localHeight_eq_finiteHeight` and the homomorphism law. Only finitely many
full local heights can occur for the translated points. Taking the union
of the corresponding compact sets and undoing the translations gives
compact containment modulo the subgroup.

`singlePlaceSpan_projected` applies this estimate to the distinguished
factor. At the other places it requires compact support modulo the local
subgroups. The projected total height is the sum of the projected
local heights by `height_eq_sumHeight`. Continuity and invariance of these
summands give the hypotheses of `singlePlaceSpan_le_heightSupport`. Thus
for the entire linear span the closed support over any compact set of
projected total heights lies in the product subgroup times a compact set.
This conclusion allows noncompact central directions.

## Semisimple ambient group and trivial central data

In `finiteSupportBounds_semisimple` the ambient height is zero because
the base-changed semisimple group has trivial rational character group.
The second bound therefore follows using the identity translation.
`CompactFibresAt` requires literal compactness of the closed support on
each full p-adic height fibre. For `singlePlaceSpan_compact` use the
identity projection and the trivial subgroups everywhere. The ordinary
factors have compact support. Since the total height is continuous, the
intersection of the closed support with each fibre is closed, hence
compact by the preceding containment.
