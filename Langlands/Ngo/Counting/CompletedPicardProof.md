# Proof of the completed local Picard comparison

`completedPicard` proves [the local quotient statement](CompletedPicard.md),
a version of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.4 (printed p. 143).

The [completed valuation](../../Galois/Local/SeparableUnramifiedCompletedValuation.md)
identifies the image of the integers with the closed unit ball, which is
open by ultrametricity. The Galois group of the maximal unramified field
acts continuously on each scalar in its completion. Applying
[`profiniteCosets`](../../GroupScheme/IntegralModel/ProfiniteCosetsProof.md)
to a representative of a class gives a positive iterate in the same coset.
Projection intertwines the two actions, giving `completedPicard_periodic`.

By `completedFixed` the fixed scalars are exactly the base field. Together
with the degree-one equation from `completedLang`, this gives the fixed
classes by `picardAut_fixed_iff`.

The inclusion of inertia invariants from `completedPoints` takes values
in coefficient points. Compose it with the inverse of `baseChangeCoeffEquiv`
to get the required map to rational points of the base change. This
equivalence respects Frobenius, so a periodic rational point maps to a
periodic coefficient point and hence comes from an inertia invariant.

For the torus assertion apply `torusComparison` to this inclusion, the
projection to the local quotient, and the given component map. The
projection has kernel precisely the integral subgroup. Its Lang equations
for all positive powers follow from `completedLang`. This supplies the last
input for triviality on inertia and the unique comparison by evaluation
at Frobenius.
