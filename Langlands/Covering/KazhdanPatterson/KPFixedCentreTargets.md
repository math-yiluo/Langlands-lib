# Local targets for the fixed-centre product trace

The product of local traces used in the argument of Flicker and Kazhdan,
*Metaplectic correspondence* (1986), §28, needs a choice of representations
at the varying finite places. `HasKPFixedCentreLocalTargets` asks that for
every irreducible model of a given ordinary component at a place and every
local splitting there be a character lift with the restriction of the
specified global central character. The local character relation follows
Zou, *Local metaplectic correspondence and applications* (2023), §3.1,
(3.2). The scalar action is required on the whole centre of the local cover.

## Identifying the ordinary component

`IsKPCompatibleCentralCharacter.localTargets` assumes the local existence
statement for [irreducible metic witnesses](KPIrreducibleMeticLocalComponentLiftStatement.md),
good regular support and local character integrability. It applies in rank
at least two with the prescribed symbol law, compatible completion maps,
a metic witness as above and a compatible global central character.

The local existence statement can return another ordinary model. The
[component comparison](KPMeticComponentComparison.md) identifies it up to
equivalence with the given one. Transport the lift along that equivalence.
The ordinary representation has a scalar character by admissibility and
irreducibility. Its scalar values agree with the corresponding values of
the cuspidal central character. Global compatibility therefore supplies
both the coefficient condition and the scalar power condition for the
[local adjustment](KPFixedCentreAdjustment.md), which retains the chosen
ordinary model.

## Simultaneous choices

`HasKPFixedCentreLocalTargets.on_finset` takes local targets and irreducible
metic witnesses at all finite places, splittings compatible with the local
cover topologies, and an irreducible essentially square-integrable component
at a distinguished place. Choose the ordinary models from the witnesses
on a finite set and choose splittings and lifts there. If the set contains
the distinguished place, the chosen ordinary model there is essentially
square-integrable by component comparison and invariance under equivalence.
These are local data for the [auxiliary trace](KPFixedCentreAuxiliaryTrace.md).
The theorem does not establish a global trace identity.
