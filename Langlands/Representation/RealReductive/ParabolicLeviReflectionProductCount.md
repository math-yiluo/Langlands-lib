# Real realization classes of noncompact imaginary reflections

`ParabolicPair.IsReflectionProductRealizationSetoid` describes an equivalence
relation on subsets of a family of commuting reflections. Two subsets are
equivalent when the composite of their reflection products is the adjoint
action of an element of the full real zero Levi on the Cartan.

`ParabolicPair.exists_noncompactReflectionProductRealizationSetoid` starts
with normalized noncompact imaginary root planes on a compact Cartan of the
identity component of the zero Levi. The first vectors of distinct planes
have zero bracket. The common monomial chart gives anti-invariant coroots
and a criterion for real realization of each reflection product. The root
reflections square to the identity because the normalization makes the
pairing of each root with its trace dual nonzero. The subset class theorem
then supplies the equivalence relation and counts its classes by the range
of simultaneous evaluations on the fixed dual torus.

An individual reflection has a lattice obstruction exactly when one of the
fixed dual points evaluates its coroot to \(-1\). For the forward direction,
the obstruction prevents real realization of the singleton product, and
fixed dual points separate its nonzero coroot class. For the reverse
direction, the common chart and the value \(-1\) exhibit the lattice
obstruction through the coroot formula for the half-turn cocycle.

The result implements the coroot quotient and dual evaluation calculation
in Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups* (1983), §3.7, equations (3.7.4)–(3.7.5) and the finite
duality argument that follows them.
