# Topology and integers of the unramified coefficient algebra

The coordinates of an `UnramifiedEtaleCoordinates F` present the coefficient
algebra as a finite product of unramified local field extensions of `F`.
Compatibility of the normalized discrete valuations gives continuity of each
component algebra map and reflects integrality along the diagonal scalar map.

Each component has its finite-dimensional module topology over `F`. Taking the
product gives `UnramifiedEtaleCoordinates.isModuleTopology`, which makes every
`F`-algebra automorphism a homeomorphism. The characterization of the integer
subring by compact closure of powers then gives
`UnramifiedEtaleCoordinates.algEquiv_mem_integralCoefficients_iff`.
