# Comparing full fixer volumes by subdivision

`fixerVolume_of_commonReduction` derives `FixerVolumeStatement` from
`CommonReductionStatement`. This comparison by indices uses the full
fixers throughout. It is an internal argument for the volume comparison
needed in Waldspurger, *Endoscopie et changement de caractéristique*
(2009), §6.9, formula (14), p. 1807.

Choose coordinates from the two realizations of the transport and a
common grid using `Chart.Realizes.common_grid`. Subdivide the segment
from \(v_0\) to \(v\) using `NoCrossing.subdivide`. For consecutive
positions \(x,y\), use a common reduction at \(x\). By
`relIndex_eq_stepStabilizer` the index \([K_x:K_x\cap K_y]\) equals
the same finite stabilizer index over both fields. Reverse the step
and use a common reduction at \(y\) to compare the other index.
The two residual groups used at the two ends may differ.

The two normalized volumes at the initial position are one by the
integral model hypotheses. `fullFixerTopology` supplies compactness and
openness at every step. Applying `real_eq_relIndex_div_mul` at each step
propagates equality of volumes to the final position by induction.

`leviMass_of_commonReduction` combines this with `leviMass_of_fixerVolume`
and `subsystemTransportStatement` to deduce `LeviMassStatement` assuming
`LeviFixesStatement` over each field and `CommonReductionStatement`.
The latter hypothesis concerns arbitrary positions in the charts being
compared, including the intermediate positions in the Levi. A common
ambient reduction at the final point alone does not supply this hypothesis.
