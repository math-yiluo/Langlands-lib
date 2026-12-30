# The passage from (3.3) to (3.4) for a common top germ

Arthur, *A stable trace formula III*, §3, pp. 30–34, subtracts two
expansions, cancels the intermediate and top terms, and uses the
ordinary germs to compare regular and singular values. Here
`InvariantGermDiagonalStatement` gives this implication on the orbital
quotients over a nonarchimedean local field of characteristic zero.

Fix comparison inputs \(C\) for the triplet and Levi inclusion \(L\),
and centres \(D,U\) for the Levi and ambient group. Assume the local
induction hypotheses for the comparison and germ pair assertions on
their indicated domains. Assume `PairedGermExpansion` with the given
finite family of intermediate terms and **one** linear top map \(g\)
in both expansions. Establishing this common top germ is a separate
comparison problem. No restriction to cuspidal tests is made here.

Write \(E=I^{\mathcal E}_M-I_M\) for `weightedDefect C`, \(p\) for
`D.ordinary` and \(B\) for `D.distributions`. The conclusion
`InvariantGermDiagonal` has the following parts.

* For each ambient orbital test class \(f\), eventually on the
  equisingular filter at \(D\),
  \[
      E(\delta)(f)=E(p\delta)(f)
        =\sum_j [p\delta]_{b,j}\,E(b_j)(f)
  \]
  for any finite basis \(b\) of \(B\). The bracket is `rowGermCoord`.
* A Levi test class \(q\) satisfies \(\delta(q)=E(\delta)(f)\)
  eventually on that filter if and only if it satisfies this equality
  for every \(\delta\in B\).
* There is a linear map \(\epsilon\) from ambient test classes to
  actual Levi tests realizing both equalities with \(q=[\epsilon f]\).
  The same choice works on every rational cut described below.

Take a clopen conjugation-invariant cut \(V\) and \(O\) whose inverse
image under semisimple part is the corresponding restriction of the
fibre at \(D.c\). Then `sourceOver M O` is finite dimensional and
the chosen test realizes \(E\) there. On nearby ambient-regular rows
in the cut the coordinate formula uses any finite basis of this
smaller space. Equality with any test class on these rows is equivalent
to equality on the entire smaller space. In particular vanishing of
the defect on these rows and on that space are equivalent. Each
eventual identity permits dependence of the neighbourhood on the test.
