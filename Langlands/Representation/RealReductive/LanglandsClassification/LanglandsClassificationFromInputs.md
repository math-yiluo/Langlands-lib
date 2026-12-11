# Langlands classification from induction and coinvariant inputs

`LanglandsClassificationFromInputsStatement` gives sufficient conditions for
`LanglandsClassificationStatement`, the conjunction of the kernel,
disjointness, and exhaustion assertions for inner-type real reductive groups.
Its hypotheses are Langlands decomposition, basic normalized induction, the
scalar opposite intertwining formula and coefficient limit, the induced
closed-chamber growth bound, and the extremal ordinary parabolic coinvariant
statement.

The proof uses `langlandsQuotientUniqueFromInputs` on the canonical
Harish-Chandra modules of the two induced representations. It takes their
compact and Lie actions as the witnesses in `LanglandsQuotientUniqueStatement`
and retains the scalar integral witnesses, the largest proper kernel, and the
quotient supplied by the kernel theorem. It fills the other two components
with `langlandsDisjointnessFromInputs` and `langlandsExhaustionFromCoinvariants`.

The combination follows the division of the classification into the largest
proper submodule, equivalence of quotients, and exhaustion in Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition (2000), Chapter IV, Corollary 4.6
(printed p. 85), Lemma 4.9 (printed pp. 86–87), and Theorem 4.11
(printed p. 87).
