# Full ordinary joint spectra

`HeckeStage.OrdinaryInputs.discrete` constructs the joint labels of the
canonical right action on \(L^2\) at all admissible levels. The group is
connected reductive, the twist is the identity and the auxiliary central
subgroup is trivial. The inputs include a smooth dimension, spectral
norms for the ordinary twist, one compact open outside product at the
initial excluded set and `HeckeSpectrum.SatakeSurjective` for the local
parametrization. No selection of representations or families is part of
these inputs.

`levels` uses `AdelicLevels.ofOutside` to construct the compact open
subgroups for every larger excluded set. At each such set `occurring`
consists of precisely the pairs of an infinitesimal character and a
character of the outside Hecke algebra for which `levelSelectedParts`
is nonempty.

For `exists_family`, take a selected irreducible subspace and a nonzero
fixed vector in it. `nonempty_canonicalL2CentralCharacter` supplies a
continuous central character. Its triviality on central elements of the
quotient subgroup gives triviality on the rational centre by
`principal_le_rationalSubgroup`. Extension to the auxiliary subgroup
requires only the identity element. Apply
`HeckeSpectrum.exists_compatible_family` to this vector and character.
The result has the required values at **every** place outside the
excluded set. `unique_family` proves independence of the chosen subspace
and vector by using `HeckeSpectrum.separates` at each such place.

The construction `joint` chooses this family for each occurring pair.
The definition of `occurring` proves `full` directly. Using the same
ordinary twist and spectral norms at every level gives `commonNorms`.
For integrability of the tests, `HeckeData.toCompactTest` gives compact
support and adelic smoothness gives continuity.

Both partition conclusions **assume** `HeckePartitionStatement`.
`partition_of_spherical` applies it at the original excluded set when the
remaining local level algebras commute. `partition` applies
`HeckeDiscrete.partition_enlarge` after adjoining the finitely many places
of noncommutativity. The conclusions give the selection and restriction
laws and, for any map on global Hecke classes, disjoint exhaustive fibres
of the isotypic parts by radius and image class.
