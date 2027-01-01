# The supplementary map from paired expansions at the norm

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 29–39, constructs the supplementary map (3.2′) by cancellation of
singularities and compact modification. This module gives a variant
using the paired source expansions and transfer. The normalization
of the supplementary term comes from *A stable trace formula I.
General expansions*, §6, pp. 83–85, (6.1)–(6.4).

## Source parameters at the boundary

`SourceCentre.RegularLifts C D L` specializes the geometric
`CompactLifts` hypothesis of `LocalSourceRecursion` to the parameter
of the source Levi on its ambient regular set. For each compact set
of parameters there must be one compact set \(V\) in the Levi such
that the central saturation \(C.Z\,V\) meets the locus of each
corresponding point. That locus fixes the parameter and the height.
This is a geometric hypothesis on the chosen parameter map.

`RegularLifts.compact_at_height` removes the central saturation at
fixed height \(y\). Only finitely many heights \(b\) occur on \(V\).
A translate reaching \(y\) uses a central element of linear height
\(y-b\). Each such central fibre is compact by the `SourceCentre`
hypothesis, so the union of their products with \(V\) is compact.

`RegularLifts.occupied` takes a compact neighbourhood of a limit
parameter in a weakly locally compact parameter space. The height is
locally constant. Hence this parameter lies in the closure of the
image of the compact set just constructed at its height. The image
is compact in a Hausdorff space, so there is a rational lift.
Jordan decomposition now supplies a semisimple representative.
`RegularLifts.limits` applies this to norms and proves `OccupiedLimits`.
This argument only needs lifts on the ambient regular locus.

## Localized elliptic data

`SupplementaryDatum.elliptic_formula_of_rows` takes `OccupiedLimits`
directly, so it also applies when that condition follows from closedness
of the occupied set. It requires matching data, the paired source
expansions with top comparisons on the parabolic kernel at occupied
centres, local induction, prior paired developments and the regular
equisingular statement. `MatchingLevi.germs_of_rows` then gives
representatives of the individual difference on all regular points
and on singular fibres. At an empty norm the representative can be
taken to be zero. `AuxiliaryHeight.GermsOn.mono` restricts regular
agreement to any separating set used for the compact modification.

By the individual equations and matching of ambient data, the
supplementary term on stable arguments equals the invariant integral
on the transfer minus the proper ambient contribution. This step
uses the comparison system, independently of any ordinary realization
of (3.1). `HasLocalRepresentatives.of_germsOn` applies the source
height slices and `elliptic_formula_of_local` gives the corrected
maps. The latter step uses individual descent, the stated character,
height and central lifting hypotheses, and the compact modification
with its lower placements, regular values, support and correction
in the prescribed character space. No individual top coefficient
comparison or finite-dimensional stable germ space is required here.

The conclusion records ellipticity of the localization and provides
`Corrected`, whose `unique`, `character` and `correction` theorems
give uniqueness and evaluation on the full character image, including
singular arguments.

In `elliptic_formula_of_rows` the target `Corrected` uses
`H.HeightComparison D`, the finite comparison of the full auxiliary
height with the projected height indexing these rows.
