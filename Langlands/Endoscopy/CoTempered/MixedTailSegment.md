# The shortened segment on one bounded family

`MixedTailSegmentStatement` gives the segment input of `MixedSelectionTable` for the Jacquet calculation in [AGIKMS, §7.6, p. 132, using Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3). The field, group carriers and representation spaces are in universe zero. The conclusion concerns a given chain and occurrence. The later use of the segment in case (c) requires the case hypothesis.

Fix a `MixedPairTower.Result` with full operator $A$, positive and negative deletions $I,Z$ and interior $R$. Assume attached linear labels, the Levi tower, `PairSeries` for these operators and `FiniteInduction` on the higher indices of the chain with the parity of $d$. The initial occurrence belongs to the scope and has parameter $\phi$. Require the following data.

* A `MixedSegmentTail.Line` realizes the full segment, its positive endpoint, its negative remainder $Y$ and the interior, with the specified induction columns. Assume the support geometry, the availability of the Levi refinements, and a `Presentation` at one occurrence in the scope with all $m$ copies of $(\rho,d)$ removed from $\phi$.
* At one occurrence in the scope with parameter `afterEven`, assume `MixedTailTarget.Positive` for $I$ and $X$. This supplies the actual positive induction columns, standard modules, infinitesimal support rule and tempered coverage.
* Assume the Levi geometry, admissibility of $Y$, the linear exchange between $Y$ and $X$, and the twisted duality isomorphisms on the irreducible models of the two classical groups.

Then the given positive family has character operator $I$. The higher derivatives commute with $I$ for every $e>d$, including indices above the chain. There is a `PairOccurrence.MixedSelectionTable.Segment` for this scope and positive operator whose bounded segment is exactly the one in the given tower. In particular this supplies the models for linked stripped and shortened occurrences. The presentation, positive family, geometric series and duality inputs remain hypotheses.
