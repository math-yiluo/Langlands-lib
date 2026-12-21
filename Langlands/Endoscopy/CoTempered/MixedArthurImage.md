# Ordinary image and existence of a terminal sign on Arthur rows

For the comparison in AGIKMS, Proposition 4.5.2, printed pp. 94–95, let `src` be an Arthur row for a family of parameters and `tgt` a row for the family obtained by interchanging the two special linear factors. The rows have the same pinned twist, additive character and correspondence. `ArthurRow.OrdinarySwap` asks for the class of the ordinary alternating Aubert operator on the source to equal the class of the target or its negative.

`ArthurRow.ordinarySwap_iff` identifies this condition with existence of a nonzero scalar in `MixedOperators.TerminalSign` for the specified source complex and target action. The forward direction uses `GLComplex.exists_terminalComparison`. Both rows are irreducible and the source has positive rank. By construction the target action twists by the automorphism used to define the source complex.

For the reverse direction, `TerminalComparison.ordinaryImage` uses the vector in the detection condition to see that the comparison intertwiner is nonzero. The terminal object of a supported irreducible input is irreducible. Thus the intertwiner to the irreducible target is an isomorphism. In `ordinaryImage_of_last` the equality of the two ordinary classes and the signed class formula for the terminal object recover one of the two possible signs of the ordinary alternating operator.

This equivalence leaves the ordinary parameter identification as a condition and does not compute the value of the twisted scalar.
