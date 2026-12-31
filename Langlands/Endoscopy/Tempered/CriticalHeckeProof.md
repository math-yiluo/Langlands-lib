# Proof of the Hecke lemmas at the critical parameters

`criticalHecke` constructs the two records field by field. For the first
record, the family projection, level, weight and multiplicity results
are combined with the trace expansions, the negative part of the
companion involution and the Hilbert sum trace. In the localization
record, the proof supplies product rows using the operator trace basis
on the global and local spaces. The regular part uses the product bounds,
local cuspidality, orbit products and trace interpolation. The remaining
fields use lifted descent and averaging, the trace ideal and cyclicity.
The supplementary product argument uses the leading orbits, sections,
traces and the same separation and interpolation theorems.

For the cofinal record the proof supplies `heckeSelectedFactors` and
constructs its factorization record from the local, individual, discrete,
Haar, spherical, pure tensor and spherical copy results. It uses
`heckeDiscreteTensor` again for the discrete term, then
`heckeUniformSpherical` and `familyCompanionTensor`. The shared universe
levels ensure the records can be applied to the same family.
