# Root-hyperplane singularities of the cuspidal tests of Eisenstein series: proof

Module `Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneProof` proves
`Langlands.Global.EisensteinCuspidalTestRootHyperplaneStatement` (module
`Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneStatement`, whose Markdown explains
the statement and its sources) as the theorem
`Langlands.Global.eisensteinCuspidalTestRootHyperplane`, in universe `u`. The proof uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The statement is the scalar form of Bernstein–Lapid, (6.18) and §8.6 (J. Bernstein and
E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
(2024), 187–234, registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`):
over a number field, the norm-one Levi pairings of the standard constant terms of `E(φ, λ)`
with cusp forms continue meromorphically. Near every point, one finite set of unipotent roots of
`P`, one exponent and one neighbourhood clear their poles, uniformly in the standard Levi, the
cusp form and the adelic point.

## Proof

The proof composes published theorems and adds no new argument. It builds the following
propositions in order.

1. `IntertwiningMeromorphicContinuationStatement`, by
   `intertwiningMeromorphicContinuationReduction` applied to `intertwiningFiniteSpan` and
   `intertwiningWeakMeromorphicContinuation`. Here `M(w, λ)φ` agrees, on the regular region,
   with a finite sum of automorphic forms with meromorphic coefficients (Bernstein–Lapid,
   Theorem 2.3 (3)).
2. `IntertwiningCocycleStatement`, by `intertwiningCocycle_of_inputs` from
   `eisensteinFunctionalEquation`, step 1, `eisensteinPointwiseContinuation` and
   `eisensteinGenericInjectivity`. This is the relation `M(w'w, λ) = M(w', wλ) M(w, λ)`
   (Theorem 2.3 (5)). As in §8.6, p. 225, it follows from the functional equation and the
   generic injectivity (8.4).
3. `IntertwiningInvertedRootExpansionStatement`, by
   `intertwiningInvertedRootExpansion_of_inputs` from steps 1 and 2. Factoring `w` into
   elementary steps bounds the poles of the expansion coefficients by hyperplanes of
   the roots that `w` inverts (§8.6, pp. 225–226).
4. `EisensteinCuspidalTestContinuedExpansionStatement` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction`), by
   `eisensteinCuspidalTestContinuedExpansionReduction` from three theorems:
   - `eisensteinCuspidalTestStandardization`, the passage from the presented parabolic `P` to a
     standard parabolic;
   - `eisensteinCuspidalTestIntertwiningExpansion`, the tested constant-term formula (6.18) for
     standard parabolics;
   - `intertwiningRestrictedCuspidalTestFromExpansion` applied to step 3. It restricts the
     tested intertwining terms to the parameters of `P` and pulls the pole directions back to
     unipotent roots of `P`.

   The cuspidal tests are then finite sums of twisted tests of fixed forms. Their
   coefficients are meromorphic on a common open dense domain, with poles along unipotent-root
   hyperplanes of `P`.
5. The target, by `eisensteinCuspidalTestRootHyperplaneReduction` applied to step 4. This
   reduction takes one local root product that clears every coefficient near a point. The
   twists contribute only entire exponential factors.

The theorem `eisensteinRootHyperplaneContinuation` (module
`Langlands.Global.AdelicEisensteinRootHyperplaneContinuationProof`) carries out the same
derivation inside its proof, without stating the target as a theorem of its own.
