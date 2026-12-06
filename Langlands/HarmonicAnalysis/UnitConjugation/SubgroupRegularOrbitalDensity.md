# Regular orbital density for large subgroups of units

`lieAlgebraSubgroupRegularOrbitalDensityFromLocalSummability` proves that
local summability of the Fourier transforms of regular subgroup orbital
distributions for all finite-dimensional semisimple algebras over
characteristic-zero nonarchimedean local fields implies regular subgroup
orbital density. The field and algebra universes are independent. For an
open finite-index subgroup of the units containing the commutator subgroup,
every invariant distribution annihilates each test whose orbital integrals
on regular subgroup orbits vanish.

The proof uses strong induction on the dimension of the semisimple algebra.
Semisimple descent supplies density away from the central translates of the
nilpotent cone under the induction hypothesis. The central-nilpotent reduction
then leaves distributions supported on individual translates. Translation to
the nilpotent cone and restriction to the trace complement of the center
preserve the needed subgroup orbital vanishing.

When the algebra equals its center, the trace complement consists of zero.
Its subgroup orbital distribution agrees with the full orbital distribution
because the centralizer of zero is the entire unit group. The commutative
trace-complement lemma shows that the restricted test vanishes. In the
noncommutative case, local summability on regular subgroup orbits and off-cone
density give Fourier stability of the trace-complement tests. The subgroup
nilpotent homogeneity argument then gives the required annihilation.

`lieAlgebraSubgroupRegularOrbitalDensity` obtains the local summability
input from compact-support Howe finiteness.

The proof adapts the density argument of Theorem 3.1 in Harish-Chandra's
*Admissible Invariant Distributions on Reductive p-adic Groups* (1999).
Lemmas 3.11–3.12 give the central splitting and reduction to nilpotent
annihilation in the full-group argument. The subgroup proof uses the trace
pairing and the subgroup descent and homogeneity results to implement those
reductions for the Fourier local summability conclusion of Theorem 4.4.
