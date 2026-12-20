# Proof of finiteness and naturality for the total proper comparison

`Langlands.Ngo.Support.cupAlgebra_properties` proves `CupAlgebraStatement`
by combining the scalar comparison with the degreewise results for
compact supports. This supplies the finite-dimensional algebra needed in
the argument for Ngô, Proposition 7.5.1.

The centrality lemma `CupScalar.central` gives the algebra structure via
`RingHom.toAlgebra'`. For proper $P$, the direct sum equivalence restricts
to `compactIncl` on each summand. On those summands `CupScalar.incl_smul`
and the formula for the specified algebra map give preservation of scalar
multiplication. Direct sum induction extends this identity to arbitrary
classes. This yields `CupAlgebra.linearEquiv` for every algebra structure
with that map.

Over a separably closed field `geometricCompact` gives a finite set of
degrees outside which each compactly supported group is trivial. Projection
to the product over this set is injective because equality in any other
degree is automatic. Each factor is finite-dimensional, so the total
compactly supported cohomology is finite-dimensional as well. Transfer
along the linear equivalence gives the result for the proper cup ring.

For a proper morphism between proper schemes, the summand calculation
uses `ProperCup.cupPullback_incl` and `ProperCup.naturality`. Direct sum
induction then identifies the total pullbacks. For a finite universal
homeomorphism over a separably closed field the compact pullback is
bijective in each degree by `geometricCompact`. Its direct sum is
bijective by `DirectSum.lmap_injective` and `DirectSum.lmap_surjective`.
Conjugating by the additive comparisons gives bijectivity of cup pullback.
