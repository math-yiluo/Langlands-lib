# Proof of exactness and faithfulness for the rational Aubert action

`rationalAubertExact` proves the finite-length form of AGIKMS v3,
Theorem B.2.3(1), pp. 158–159, together with the properties in
`RationalAubertExactStatement`.

For a standard support $I$ the corrected exactness theorem
`rationalCorrectedTheorem36` gives exactness of the complex before
removed-root degree $r-|I|$. For the incoming differential at that degree,
`sharpFunctor_map_isShortExact` uses the preceding exactness to prove
injectivity on the left after passing to cokernels. The termwise exact
sequence supplies exactness in the middle and surjectivity on the right.
`StandardComplex.assembledSharp_preservesShortExact` applies this argument
to each component, using the finite-length preservation of induction and
Jacquet functors. `rationalAubertAction_exact` restricts the resulting
preservation theorem to the full finite-length category.

For an irreducible input choose a cuspidal series. Membership gives the
corresponding support condition, hence `rationalAubertIsoSharp` applies.
Transporting `rationalSharpIrreducible` along its inverse proves
irreducibility of the result. This is the assertion of Theorem B.2.3(3).

The lemma `PreservesFiniteLengthShortExact.faithful` detects nonzero
morphisms by a simple subquotient of their image. Exactness and preservation
of irreducibles therefore give faithfulness on finite-length objects.
The proof uses the additive and complex-linear structure of the
construction and the natural comparisons `rationalAubertRankIso` and
`rationalAubertSupportIso` to finish the conjunction.
