# The connected comparison for a stable Levi constituent

Let the Levi contain the outside involution and suppose that the restriction
of its coefficient remains irreducible. This is the single-support case of
AGIKMS, Appendix B.3. The construction uses the connected comparison of
Theorem B.2.3(5) as a hypothesis. It distinguishes two maps that have to
agree for a test of the component action to apply to the operator model.

For a rational chart $E$, signed terminal data $C$, ambient rank $t$ and
full representations $A,X$, `RestrictedComparison` records an isomorphism
between the restrictions of $T(A)$ and $X$. Here $T$ is the full signed
terminal functor in degree $|\Delta|-t$. The data include agreement of
the family of parabolics with the chart, finite length of the restriction
of $A$, and the common rank there.

For an opposite pair of parabolics, `stableAtRank` first identifies the
restriction of the full terminal functor with the connected terminal
functor on the restriction. It then uses `stableIso` on the inducing side,
the connected `terminalOpposite`, the induction of the connected Levi
isomorphism, and finally the inverse of `stableIso` on the opposite side.
The restriction isomorphism on the inducing side also transfers finite
length and the common rank. `stableComparison` supplies the rank by
`rankOfIrreducible` and the Levi isomorphism by `iso_of_isAubertDual`.

For the operator model, first use $T(A)$ itself as a full target. This
gives the natural identification of its restriction with the connected
Aubert functor on the finite-length category. Composing the inverse with
the given restricted comparison defines the model's isomorphism $\iota$.
Assuming faithfulness of the connected action, `model` uses this $\iota$
to conjugate the image of the specified invertible operator. The auxiliary
induction functor is an input to the model.

`terminal` gives the naturality square on all full-group endomorphisms.
`terminal_apply` cancels the reference identification with its inverse
to recover the original restricted comparison on every vector. Thus the
outside-action tests on a `TerminalComparison` apply to precisely this
map. A restricted comparison alone does not assert that it intertwines
the outside involutions.
