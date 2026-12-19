# From iterated Weyl integrals to the Whittaker equation

This module combines the induction and multiplication of Weyl integrals
in `WeylReduction` with the block comparison in `BlockApplication`.
The motivation is AGIKMS, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, Theorem 1.8.1, p. 27, Proposition 2.1.7,
p. 38, and §§2.3–2.4, pp. 41–44.

`Lift.LineEvaluations` supplies the source Jacquet continuation on a complex
line, the meromorphic evaluation after the unnormalized operator and
continuity at zero after the normalized one. It makes no assumption on
the product of the coefficients. Given `Lift.HasReduction` near a point
of the continuation domain, `of_reduction` obtains the initial product
equation by applying `Lift.HasReduction.coefficient` to each section.
In particular the right subtree of a product uses the pullback by the
representative correction in `WeylReduction`.

For tempered irreducible p-adic GL blocks, `BlockLine.Operators.Reduces`
uses these reductions with the actual ordered list of maximal coefficients,
the unnormalized family on the given line and the transported target
functional. The list must enumerate the inversions once and the direction
must be positive on them. `stable_of_reduction` under ordinary matching
and `twisted_of_reduction` under pinned matching then give the equality of
linear forms at zero by `Operators.stable` and `Operators.twisted`. The
twisted result takes `PinnedPairTransport` explicitly. Constructing the
reductions and providing the analytic inputs remain hypotheses.

The identity permutation admits a direct proof. `Operators.one` uses
`normalized_num_of_eq_one` and regularity to identify the normalized
value with `inducedIdentity`. The block model undoes the tensor
permutation on output. Pullback of the source functional by the forward
reindexing cancels this operation pointwise by `Parabolic.map_map_symm`.
This gives the equation for any source Whittaker functional without a
choice of line, list or initial region.
