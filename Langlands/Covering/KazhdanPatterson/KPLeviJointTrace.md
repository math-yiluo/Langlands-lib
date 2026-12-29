# Orthogonal decomposition by Hecke parameters

`KPLeviTraceTerm.of_heckeGenerators` derives the orthogonal family in
`KPLeviTraceTerm` from generators for a space containing the range of the
intertwined test in its closed span. Each generator must have a simultaneous
parameter satisfying `KPLeviParameter`. The operators for the two flags of
each standard test must be Hilbert adjoints. The test is trace class and the
intertwining operator is bounded.

`kpJointHeckeSpace` imposes all the scalar equations for a given parameter.
The solution space is closed as an intersection of equalizers of continuous
maps. If vectors in two such spaces pair nontrivially, moving a standard
operator across the inner product gives equality of the corresponding
scalars. At each place `eq_of_standardHeckeScalar_eq` recovers the parameter
from these equalities. Thus distinct parameters give orthogonal spaces.

Index by all allowed parameters and take the full simultaneous eigenspace
at each. Every generator belongs to one of these spaces. Monotonicity of
closure proves the range condition. This construction allows several source
spaces with the same parameter and uses no multiplicity assumption. The
word expansion then follows from `KPLeviTraceTerm.expansion`.
