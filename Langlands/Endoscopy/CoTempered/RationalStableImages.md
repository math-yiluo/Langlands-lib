# A stable comparison and the full summand maps

This is a consequence of the component trace criterion and the rational
terminal model, motivated by the use of opposite induction in AGIKMS
(Appendix B, §§B.2–B.5). Fix a `RestrictedComparison` from the terminal
object to the target \(X\) on the identity component \(K\). In particular
the degree is the number of simple roots minus the common support rank.
Assume \(K\) is σ-compact.

## Endomorphisms

`RestrictedComparison.fullEndomorphisms` assumes a finite splitting of
\(X|_K\) into pairwise inequivalent simple representations. The inclusions
give smoothness and hence each summand has countable dimension by the
σ-compact Schur argument. `TerminalComparison.fullEndomorphisms_of_distinct`
then applies to the connected comparison. This allows permutation of the
summands by the other component. No trace identity is required here. The
operator model uses faithfulness of the connected Aubert action.

## Assigned summands

For `RestrictedComparison.images` assume a **full** splitting of \(X\)
whose summands restrict to pairwise inequivalent simple representations.
Assume the twisted distributions of the terminal object and \(X\) on the
outside coset agree up to \(\chi(\epsilon)\), with \(\chi\) trivial on \(K\).
The hypothesis `TraceAgreement` includes admissibility of both restrictions.
`ComponentFamily.equivOfSplitTrace` promotes the given comparison to a full
isomorphism to \(\chi\otimes X\).

The old splitting is independent of the target splitting. Its summands
are identified with the specified irreducible models, with the dual labels
and the `Assignment` tests for that same \(\chi\) as hypotheses. The
reference full comparison supplies the rank and the terminal equivalence on
each such model. `DualImages.ofCommonCharacter` removes the twist on all
objects and transports both inclusions and projections. `images_total`
identifies the resulting total map pointwise with the terminal comparison
used for endomorphisms. This follows from `terminal_apply` since the trace
criterion keeps the connected linear map unchanged.
