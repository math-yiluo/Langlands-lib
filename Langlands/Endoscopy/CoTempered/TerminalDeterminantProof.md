# Proof of determinant commutation for terminal images

The theorem `terminalDeterminant` proves `TerminalDeterminantStatement`:
for a packet table `B` at a key `x` with regular Haar measure, an index-two
presentation `D` of the identity component, Aubert models `M`, a
determinant twist `d` and a class `π` such that `π` and `d.twist π` form a
`TerminalDeterminant.Pair` (one full terminal functor, one degree and one
component correction character for both classes), the assigned Aubert
dual commutes with the twist: `M.dual (d.twist π) = d.twist (M.dual π)`.
The proof has three steps.

**The determinant twist is the quotient twist (`spectral`).** The
quotient character `D.character` of the index-two presentation is `1` on
the identity component and `-1` off it. `Tempered.residualSpectrum` gives
the linear independence of characters, the splitting of a test function
into its two components, and a determinant twist `t` with equivalences
between the chosen model of `t.twist π` and the twist of the chosen model
of `π` by `D.character`. For the arbitrary determinant twist `d`, split a
test into its two components and compare the traces of `d.twist π` and
`t.twist π` on each component, using the trace formula of a determinant
twist on each. Linear independence of characters identifies the two
classes, so the chosen model of `d.twist π` is equivalent to the twist of
the chosen model of `π` by `D.character`.

**Passage through the terminal functor (`sharp`).** Unpack the pair: a
terminal datum `C`, a degree `k` and a correction character `χ` trivial on
the identity component, with `ComponentAssignment.Summand` for both
classes. Map the isomorphism from the first step through the full
terminal functor in degree `k`, and compose with `TerminalData.twistIso`,
which commutes the full functor with the quotient twist.
`ComponentAssignment.Summand.assigned` identifies both terminal images with
the `χ`-twists of the assigned models `M.sharp`. The resulting equivalence
carries the same correction twist by `χ` on both sides, since the
quotient twist and the correction twist commute (`twist_twist` and
commutativity of the product of characters). Cancel `χ` with
`untwistIntertwining`, keeping the underlying linear equivalence. This
gives an equivalence between `M.sharp (d.twist π)` and the twist of
`M.sharp π` by `D.character`.

**Conclusion (`model_eq`).** `DualImages.assignedEquiv` compares the
assigned models `M.sharp` with the chosen models of the dual classes
`M.dual`. Apply the first step again, to the class `M.dual π`, to replace
the twist by `D.character` of the chosen model of `M.dual π` with the
chosen model of `d.twist (M.dual π)`. The composite is an equivalence
between the chosen models of `M.dual (d.twist π)` and
`d.twist (M.dual π)`. The helper `model_eq` shows that two irreducible
classes with equivalent chosen models are equal, by equality of
irreducible isomorphism classes
(`SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv`).
