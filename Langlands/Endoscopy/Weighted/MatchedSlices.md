# One normalized slice for all central translates

The equisingular step of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.4.5(2)–(3), pp. 304–305, uses both
the original ordinary comparison and the ordinary comparisons entering
the stable recursion. This module derives the slice hypothesis of
`OrbitalShifts` from point formulas and matching of specializations.

## Ordinary charts

`SliceChart` fixes an ordinary form, its topology and a Levi slice with
its Haar choices. It presents the ambient group in rational coordinates
on a connected reductive group and specifies a twisted Levi chart, a
class quotient with semisimple specializations, and the assumptions of
`LeviSlices.relative_unit` on the inverse group identification, character,
Iwasawa decomposition and equisingular integrals. The twist has finite
geometric outer order. The relative determinant of the class chart sets
the ratio in `normalized`.

The comparison `Matches` uses the specified embedding of the local field
into the geometric field and `ClassChart.Matched`. For an equisingular
geometric class, `value_ne_zero` follows from `RelativeComparison`. The
topology of the twisted space is Hausdorff by the homeomorphism at the
ordinary base point. Hence in characteristic zero with locally compact,
Hausdorff, totally disconnected label space, `unit` gives `UnitData` and
`AtClass` at each label with nonzero determinant.

## Central translation

A map of labels is `Central` if it lifts to left multiplication in Levi
coordinates by a point $z$ with trivial inner automorphism of the ambient
group scheme. For a point with coordinate $m$, the equality
$\operatorname{Int}(zm)\theta=\operatorname{Int}(m)\theta$ leaves the
relative function unchanged. Since the point map to labels is surjective,
`value_central` holds on the whole label space. This argument uses the
function at the point and requires no equivariance of the choice of
semisimple specializations.

## Simultaneous application

`MatchedSlices` uses the same geometric group, Levi, class representatives
and field embedding for the original and all auxiliary comparisons. It
requires matching at the ordinary image of each stable label and at its
chosen auxiliary image at each node. The original Levi subgroup agrees
with the one used for regular matching. Each auxiliary action on labels
must be central in the preceding sense. In `MatchedSlices.slices` one
chooses the normalized chart at each node before quantifying over central
translations. Nonvanishing at the chosen image then suffices for every
translate. This supplies exactly the two families of `UnitData` with the
local field, Lie spaces and geometric field in the same universe. The
existence of the charts and matching data remains a hypothesis.
