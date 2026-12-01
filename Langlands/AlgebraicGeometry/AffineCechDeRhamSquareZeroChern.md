# Corrected pullback of the first Chern cocycle

Let two line bundles on the source and target have frames on the chosen affine
covers. Suppose the source transition units agree modulo the extended square-zero
ideal with the target transition units pulled back by the local lifts.
`firstChernCocycle_sub_cochainTwo` computes the difference between the source
first Chern cocycle and the corrected pullback of the target one. On each pair
intersection the additive ratio is the source unit divided by the target unit
pulled back at the first vertex, minus one. The negative of this function cochain,
with zero chart forms, is a primitive for the difference.

The Čech coboundary of the ratios is the negative contraction of the logarithmic
differential on the back edge. This follows from the multiplicative cocycle
identities on the two covers. The difference of the mixed components is the
exterior differential of the ratios. The chart two-form components vanish.
Consequently `degreeTwoQuotientPullback_firstChern` identifies the classes modulo
total boundaries. This is a local Čech calculation for the first Chern class in
the construction of the filtered Poincaré pairing in Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, revised 14 March 2021,
§2.1.6 and printed p. 156.
