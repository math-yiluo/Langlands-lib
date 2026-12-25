# Transport of full-group terminal models

`terminalAction` proves `TerminalActionStatement`, an internal step of the
co-tempered comparison formalism described on the page of
`Langlands.Endoscopy.CoTempered.TerminalAction`. Both conjuncts are proved
directly from the comparison and splitting interfaces of the Library.

## The component equation

Unpack `Outside` into the index-two subgroup \(H\) with its datum \(D\), the
comparison \(L\), the character \(\chi\), the inclusion of \(H\) in the image
of the restriction, the alternative on \(\chi\) and the outside equation.
The character is trivial on \(H\) in both alternatives: for \(\chi = 1\) by
definition, and for \(\chi\) the quotient character by
`IndexTwo.character_of_mem`.

With this triviality, `AubertModel.TerminalComparison.fullEndomorphisms_of_component`
gives `M.FullEndomorphisms`, using the stability of the restricted category
under retracts. The same data give
`AubertModel.TerminalComparison.signedEquiv`, an equivalence of
\(F(\sigma)\) with the twist of \(\rho\) by \(\chi\). If \(\chi = 1\),
`Langlands.twist_one` removes the twist and gives the first alternative of
`Total`. Otherwise \(\chi\) is the quotient character and the hypothesis
supplies a support projection of \(\rho\), which gives the second
alternative.

## Passing to the packet

Take the terminal models \(M\) from `Induces`, a choice of counts and a
splitting, and fix a residual occurrence \(d\). `Induces` at \(d\) gives the
group isomorphism \(e\), the additive functor \(F\), smoothness of the
induction, the values of \(F\) on irreducible representatives embedding into
the induction, and `Total` for the transported induction.

For each summand of the splitting at \(d\), the summand inclusion is
injective because the corresponding projection retracts it. The field
`InductionData.preserves` of the counts identifies the label of the old
packet at the matched occurrence with the label of the summand. Hence the
value of \(F\) on the pulled-back summand model is the terminal model
`M.sharp` at the label obtained by the transport of `Swap.old`. The
hypothesis `M.dual = J.dual (B.P x).group` of `Induces` identifies the dual
of this label with the label in the output packet.

In the first alternative of `Total`, `DualImages.ofAssignment` assembles
these identifications and the total equivalence into `InductionImages`. In
the second alternative, `DualImages.ofExchangedSupports` first removes the
quotient twist from the total equivalence by the support projection; the
identifications of the individual summands are unchanged.
