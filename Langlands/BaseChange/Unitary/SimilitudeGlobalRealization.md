# Global realization of the local field case

`similitudeGlobalRealization` proves `SimilitudeStableBaseChangeGlobalRealization`
for the given local field \(F\), field \(Q\) and commutative algebra \(E\) in
universe zero. The proposition imposes the unramified quadratic hypotheses
on \(Q/F\) with its nontrivial involution and the cyclic unramified étale
hypotheses on \(E/F\) with its generator. It allows products of fields for
\(E\). The conclusion gives a global datum and identifications at the
prescribed completion respecting scalars, involution and generator.

The proof applies
[`similitudeStableBaseChangeGlobalRealization`](SimilitudeGlobalRealizationProof.md)
to two results. The first,
[`similitudeFiniteWeakApproximation`](SimilitudeFiniteWeakApproximationProof.md),
supplies finite weak approximation for similitude groups with involution of
the second kind. The construction uses this for both the base algebra and
its scalar extension. The second,
[`totallyRealCyclicEtaleGlobalization`](TotallyRealCyclicEtaleGlobalizationProof.md),
realizes the prescribed local cyclic algebras and generators in a totally
real cyclic extension. The construction supplies the auxiliary places
needed for that prescription. Both inputs are thus discharged for all the
parameters of the realization statement.
