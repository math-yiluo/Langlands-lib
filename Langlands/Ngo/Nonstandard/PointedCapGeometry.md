# Stable support geometry from the pointed cap data

This combines the support filtration of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§7.6–7.7, with the stable part of the pointed
argument for Theorem 7.8.3.

`HasPointedCaps` concerns a complex $C$ on the pointed geometric chart.
For generic support parameters and a system of support summands, it
requires finite dimensional generator spaces of ranks $2(d-\delta_i)$,
compatible exterior actions free on the total stalks, local cap lifts,
and [transport on the resulting support blocks](PointedCapTransport.md).
Only supports meeting the designated open index the stalks. The blocks
use all occurring supports.

`HasPointedCaps.free` assumes the statements on cap rows, filtration and
support geometry, the defect loci, a finite dimensional irreducible base
over a finite or geometric field, and an open immersion. Given the
vanishing of the perverse steps and a presentation as a retract of a
complex with split perverse degrees, it chooses generic points with
the minimum defects and constructs the support summands by finite length.
It then applies `pointedFreeAction_of_transport` to obtain the free
action on the distinguished generic rows.

`PerverseAction.hasStableSupportGeometry_of_caps` uses this result for
the corrected trivial-character retracts on the geometric base of a
proper model with smooth source. The model has a fibre dimension bound,
a filtration, split geometric perverse degrees and a retract realizing
the total complex of the action. The support splitting statement applied
to smooth purity supplies vanishing for each composite retract. The
[geometric orbit trace](StableTopFiber.md) supplies the locally free top.
The [proper model argument](ProperStableSupport.md) then gives
`HasStableSupportGeometry` on the indicated good open. This is the
geometry input to `PerverseAction.Stable.fullSupportMeeting`.

The theorem assumes the ceiling, splitting, support geometry, cap row
and filtration statements. It also requires the indicated defect and
dimension hypotheses, equivariant reflection, lifts of the actions,
the fibrewise orbit trace and `HasPointedCaps` for the corrected
summands. It does not construct a Hitchin model satisfying these inputs.
