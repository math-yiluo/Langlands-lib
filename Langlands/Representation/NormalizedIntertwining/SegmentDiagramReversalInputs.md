# The internal reversal in the segment diagram

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.8 and §I.11, the internal reversal has the segment-ordered blocks
as its source. Its image is induced from the local images.

`HasSegmentReversalFactorization` packages this factorization for a
restricted reversal. It provides, at each center t, a surjective induced
quotient D(t) onto the induction of the local images and an injective
induced inclusion E(t) from it. Each family is induced by a single
compact-chart map that serves every center. For every restricted
presentation regular at t, its value at t is the composition E(t)∘D(t).

`genericSegmentDiagram_reversalInputs` takes two analytic statements as
premises: `RefinedIntertwiningAtPointStatement` and
`TemperedHolomorphyStatement`. Its further hypotheses are the following.

- The original blocks are irreducible and admissible.
- Each original block is isomorphic to a twisted induction of
  irreducible, admissible, tempered factors whose real shifts have
  absolute values less than one half.
- Each local image J_i has a specified identification with the range of
  a regular normalized value of the local longest operator, at the
  centered offsets k_i/2 − j.

Under these hypotheses the theorem gives holomorphy of the restricted
internal reversal at every center together with its factorization.

The holomorphy uses the tempered refinements. Each inversion of the
internal reversal lies within a segment and has a gap of at least one in
its real parameters. Refinement preserves the positivity of this gap,
so `TemperedHolomorphyStatement` applies to the refined operators and
`RefinedIntertwiningAtPointStatement` transfers the result to the
original blocks. For the factorization, the proof unwraps each regular
local value with its identification of the range with J_i and applies
the restricted factorization of the reversal. The permutation and
inverse preceding the internal reversal cancel on the block shape,
representations, and parameter coordinates.
