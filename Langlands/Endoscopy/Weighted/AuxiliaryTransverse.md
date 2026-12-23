# Standard comparison at a transverse place

Halleck-Dubé, Lemma 16.22, pp. 160–165, reduces the calculation to the
unweighted contribution and one common value on the relative Levi lines
containing a distinguished root. `LeviSpaces.transverseValue` uses a
bottom mass $m$ and assigns $z$ to those lines and zero to every other
nonbottom row. `transverseTable` expresses the same rule for subsystems
in the ambient root indices with their induced action.

`InducedDatum.transverse_nodeAt` identifies these formulas for each
induced presentation. The base node detects the bottom Levi, and pulling
back the character frame preserves both fixed flats defining the relative
space. The dimension in the fixed space agrees with that in the ambient
space by the inclusion of the fixed space.

`InvariantCut.evaluate_transverse` computes the endoscopic expansion.
At the bottom it evaluates directly to $m$. Elsewhere the base cannot
occur by uniqueness of the admitting Levi. At each admitted node the
fixed flats agree with those of the ambient row by ellipticity. On a
relative line containing the root one can thus replace the table by
`rootTable` on the entire recursion and apply `evaluate_rootTable`.
In all other cases the table vanishes on every admitted node since
descendants can only lose roots.

`Auxiliary.comparisonOfTransverse` takes the ordinary value formula on
the original and all induced intervals, together with $m\ne 0$ and a
root outside the original inducing Levi. It constructs `Comparison`,
including the nonzero factor needed for cancellation. The ordinary
integral calculation is a hypothesis of this construction.
