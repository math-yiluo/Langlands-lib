# Concentration on a rational cuspidal support category

For a rational chart \(R\) with simple roots \(\Delta\),
`R.InSeries I A` requires a finite-length smooth representation \(A\)
in the support category indexed by \(I\subseteq\Delta\). This condition
allows reducible \(A\). For irreducibles `seriesOfIrreducible` chooses
an index using `rationalAubertSeries_exists` and passes to the support
category by `rationalAubertSeries_support`.

`R.concentrated` gives the conditions on the connected normalized complex
used for the Euler calculation of AGIKMS, Appendix B, §§B.4–B.5. The
terminal degree is \(m=|\Delta|-|I|\), with degrees indexed by the number
of removed simple roots. Its three conclusions follow as follows.

* `SharpClassFormula.degree_hasFiniteLength` applies to each homogeneous
  degree because the standard induction and Jacquet functors preserve
  finite length. `rationalPointsFiniteLengthAdmissible` then gives
  admissibility.
* `canonicalRationalCorrectedTheorem36` gives exactness below \(m\)
  in the same removed-root convention.
* If the removed set \(s\) has more than \(m\) elements, the retained
  set \(K=\Delta\setminus s\) has fewer than \(|I|\) elements.
  Association preserves cardinality, so no associate of \(I\) is contained
  in \(K\). By `rationalSupportCategoryJacquetVanishing` and
  `jacquet_subsingleton_of_card_lt`, the Jacquet space is zero. The
  induced smooth functions with values in this space also form a zero
  space. This proves vanishing term by term.

`Matches.exactTerminal` applies the chart transport in
`TerminalConcentration` when \(A\) is the rational model of the
restriction of a full representation. This also yields admissibility
of the terminal quotient. No condition on the action of an element
outside the identity component is used in these deductions.
