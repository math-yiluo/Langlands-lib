# Closing the finite exceptional residual by spectral comparison

`DescentSpectralStatement` combines the reduction in Mœglin–Waldspurger,
vol. 2, VII.3.5–6, pp. 792–794, with the application of spectral
stabilization to the geometric identity X.8.5(1), p. 1247. It takes
`DescentResidualStatement` as an implication premise.

A `Host` fixes a triplet over a number field, an adelic twist, levels,
ramification set and spectral data. For every finite set of finite places
containing the ramification set, `LevelData` specifies an occurrence in a
geometric system with a parameter expansion. Its triplet agrees with the
fixed one. The level data also include the group, twist and level
identifications, the test map and the expansions in common orbital
coordinates. The exceptional set used by `LevelData.side` is the inverse
image of the exceptional product parameters under the local parameter map.
The comparison on its complement is an argument of `side`.

`Host.Premises` requires the centre and localization identities and the
comparison away from exceptional global parameters in the non-quasi-split-
inner case. Once the reduction and finiteness at every level are available,
it requires `Situation.Inputs` for exactly these geometric sides. These
include spectral realization, the endoscopic hypotheses and exhaustion,
orbital independence and a compatible formula with its induction and
separation hypotheses.

`Host.Solved` gives finiteness and a reduction yielding the trace, spectral
and test identities, equality of the orbital coefficient vectors on the
remaining classes, and equality of the two geometric distributions at every
class. It also gives endoscopic and invariant parameter equality at every
global parameter of each selected occurrence. The statement is conditional
on the specified inputs and makes no coverage assertion about the systems.
