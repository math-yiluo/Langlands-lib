# Common general position for different root sets

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.4.4–8, pp. 303–309, compare the two distributions using central shifts. The stable recursion can involve several ordinary calculations. This module gives an internal criterion for combining them when the calculations use different finite subsets of the characters in the comparison.

## Restricting the estimates

Let $S\subseteq T$ be finite sets of integral characters on the same split torus. General position for $T$ implies general position for $S$. Moreover `positiveSpan_mono` embeds the positive logarithmic span for $S$ in that for $T$. Thus a generic equality of a constant with a positive logarithmic sum for $S$ gives such an equality for $T$. Separation of constants for $T$ implies separation for $S$.

`WeightedDescent.enlarge` changes the bound on the root sets in the Levi diagram from $S$ to $T$. Every individual root set, generator, ordinary form, induction map and coefficient stays fixed. `WeightedDescent.Realizes.enlarge` therefore retains descent, the top form and invariance of the span under translation. In the estimate it uses the same exponent, bound and neighborhood, restricting the inequality to general position for $T$.

In characteristic zero, `unitDescent_common` assumes `UnitDescent` on $S$, separation on $T$ and a locally compact totally disconnected Hausdorff space of class labels. It first applies `UnitDescent.realizes` with `deformationGerms` and separation on $S$. Only the resulting weighted descent and its estimate are enlarged. The span still contains every distribution of finite orbital support. In particular this argument requires no change of filter in a defining limit. `AuxiliaryRows.UnitMotion.common` preserves the auxiliary translation and its row and commutation laws by the same construction.

## Application to stable distributions

`OrbitalShifts.compare_subsets` assumes the family of `InducedRegular` data and the scalar identity on the ambient strongly regular rows of every member. At the chosen member it takes `InducedClasses` and the full `OrbitalShifts` hypotheses described in `OrbitalShifts.md`. These include the two Haar realizations and chart actions, compatible diagrams, geometric shifts, lifted class sections, equisingular slices, restricted characters and the bound `Fintype.card restricted.B ≤ P.dim` on the full absolute root index. The field is nonarchimedean local of characteristic zero, with residue characteristic greater than five and the exponential bound in the induced data. The target Levi has the indicated topological group and Borel structures and is locally compact and second countable.

The ordinary chart calculation is required on a subset $S_0\subseteq S$. Each auxiliary lift at a node $n$ requires its own chart calculation on $S_1(n)\subseteq S'$. `OrbitalShifts.common` derives separation for the two common lists from `rootBounds` and `pairedSeparation`. It uses the rational and stable translations of `OrbitalShifts` and enlarges the realized ordinary estimates as above. The unit norm conditions and slice data give `classGerms`. Applying `auxiliaryRows` to the enlarged auxiliary motions supplies the ordinary estimates on the lifted distributions for the same stable translation.

Finally `inducedExtension` gives finite orbital support of the transferred distribution and equality of the endoscopic sum with the ordinary evaluation on transfer, for each stable distribution of finite orbital support. The construction is conditional on the stated geometric and ordinary inputs. It does not derive them for all unramified data.
