# Discrete-series exhaustion through a compact central product

`HasDiscreteSeriesParameterExhaustion` is the exhaustion clause of
`DiscreteSeriesParametrizationStatement` at a fixed Haar measure and compact Cartan subalgebra.
The regularity and character formula of the parameter are part of `IsDiscreteSeriesOfParameter`.
The semisimple exhaustion assertion comes from Harish-Chandra, *Discrete Series for
Semisimple Lie Groups II*, §41, Theorem 16, printed p. 96.

`hasDiscreteSeriesParameterExhaustion_of_derived` restricts an irreducible discrete series
to the derived group. The connected central torus acts by a scalar character and its Haar
measure has total mass one, so restriction preserves irreducibility and square integrability.
The derived parameter determines the action of the derived centre by
`discreteSeriesParameterCentreAction`. On the intersection with the central torus both
characters give the action of the same element. This agreement lets
`compactCentreDiscreteSeriesParameterLift` lift the derived parameter using the differential
of the torus character. The regular character and its compact Cartan formula extend by
multiplying the derived values by the torus character. The passage through the central
product follows the proof of II.5.4 in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed., printed p. 41.

`hasDiscreteSeriesCompactCartanCharacterFormulas_of_exhaustion` takes the regular
character and formula furnished by exhaustion. The split character is trivial because
the split Lie algebra is zero, and regularity makes the positive roots of the parameter
a positive system.
