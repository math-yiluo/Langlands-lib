# Pullbacks and traces in the small-level Hecke action

For a transporter of small levels, the colimit leg after pullback
equals the action of its ordinary finite-adelic element on the original
colimit leg. `towerLeg_apply_transporter` uses the colimit's
transporter relation and the inverse-opposite convention for the
ordinary representation. If the output level lies in the conjugate of
the input level, the double coset acts by this pullback.

For a normal level inclusion, a trace whose pullback is the deck sum
equals the tower operator for \([K\,1\,J]\), where \(J\subseteq K\)
are the ordinary levels. `smallCMResidualCosetsEquiv` is the equivalence
of coset spaces induced by inverse-unop on the level group. The trace
identity uses this equivalence and reindexes by inversion of the
residual group, since the deck arrows are inverse right translations.
Every term then agrees in the colimit, and the output-level leg is
injective under the fixed-vector comparison.

The normal core in the output level of its intersection with the
conjugated input level gives a small normal refinement for each
double coset. The pullback to this refinement followed by the
trace agrees with the double-coset operator multiplied by the
index of the refinement in the intersection.
