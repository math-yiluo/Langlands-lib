# Nonvanishing of the inverse-transpose twisted trace

`Langlands.Shimura.ClozelPadicPlace.harrisClozelLocalTrace` proves
`HarrisClozelLocalTraceStatement`. Fix the field data, rank, irreducible
admissible representation \(\rho\), intertwining equivalence \(I\) and Haar
measure of that statement. Write \(\sigma(g)=Jc(g)^tJ\),
\(\theta(g)=\sigma(g)^{-1}\), and let \(T\) be the distribution
\(f\mapsto\operatorname{tr}(\rho(f)I)\). The regular set consists of those
\(g\) for which \(g\theta(g)\) has separable characteristic polynomial.

## Finding one point in the support

`continuous_theta` uses the module topology to prove continuity of the
involution on units. Since its square is the identity, one can take compact
open subgroups stable under it. The singleton case of
`exists_twistedDistribution_test_values` applies to the prescribed injective
intertwiner and gives a test \(f\) with \(T(f)=1\).

The key estimate, [`Lattice.cut_test`](HarrisClozelLocalTrace/Estimate.md),
gives another test \(\varphi\) which agrees with \(f\) on the entire singular
set and has \(T(\varphi)\ne1\). If the support of \(T\) were contained in
that set, `Distribution.mem_supportedOn_support` would give
\(T(\varphi-f)=0\). Thus there is a regular point \(\delta\) in the
support. This uses only the distribution itself and requires no character
density theorem.

Continuity of the twisted norm and openness of regular semisimplicity give
`regular_open`. For any open neighbourhood \(U\) of this **same** \(\delta\),
`small_test` intersects \(U\) with the regular set. Vanishing on all tests
supported there would make the restriction zero, by extension of tests by
zero. This contradicts membership in the support. The resulting test is
regular-supported, is supported in \(U\), and has nonzero twisted trace.

## How the estimate works

Restrict \(f\) to the union of the level \(r=N^2\) congruence cosets meeting
the singular set. Three bounds control the trace of the restriction.

1. [FiniteTrace](HarrisClozelLocalTrace/FiniteTrace.md) writes it as a sum
   of integrals indexed by lattice classes. The Cartan vectors of the classes
   lie in a box of radius \(nr\). There may be many classes of one type.
2. [Displacement](HarrisClozelLocalTrace/Displacement.md) and
   [Growth](HarrisClozelLocalTrace/Growth.md) bound each nonzero diagonal
   trace by an exponential in \(N\). The representation need not be unitary.
3. [Packing](HarrisClozelLocalTrace/Packing.md) bounds the **sum** of the
   volumes for a single type using disjoint subsets of the integral group.
   [Resultant](HarrisClozelLocalTrace/Resultant.md) gives \(2^{LN}\) additive
   translates of each contributing set with bounded multiplicity, for any
   fixed sufficiently large integer \(L\) and then sufficiently large \(N\).
   Their number absorbs the exponential losses and the polynomial count of
   types. This yields a trace of absolute value strictly below one.

The inequalities use finite sums and positive real scaling constants.
The rank-zero case is included. Normalization by determinant degree uses a
separate zero-rank branch where necessary, and estimates quantified over
indices are vacuous there.

## Source and scope

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145, §4.4, proof of
Proposition 4.11, printed pp. 129–130 following (4.21), uses nonvanishing on
the regular set to choose a local test. Lemme 4.10 on p. 128 motivates the
small-support formulation for association as in (4.15) on p. 125. The lattice
and volume estimates above are an independent derivation of the local trace
step. The theorem requires no associated test or measure on the unitary group.
