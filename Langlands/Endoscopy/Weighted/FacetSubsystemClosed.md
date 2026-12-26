# Closed root sets of restricted charts

`Facet.ClosedSubsystem D R W` expresses three conditions on the indices in the
based datum $D$. We have $R\subseteq W$, the image of $R$ in the character
lattice is stable under negation, and a sum of two roots of $R$ belongs to $R$
whenever it is a root of $W$.

`Chart.NormalizedBy.closedSubsystem` proves these conditions for a chart
normalized by words on $W$, assuming `WaldspurgerGood N (ringChar k)` and
$\operatorname{rank}_{\mathbb Z} X\le N$. Only the ambient chart and its
restriction are needed from the normalization. Reflection in a root of the
restricted chart gives its negative.

To prove closure under sums, work over the separable closure of the local
field. For each triple $a+b=c$ in $W$, `five_le_of_good` gives residue
characteristic at least five. Vanishing of one of $1,2,3,4$ in the separable
closure would imply vanishing in the local field, then in its ring of
integers and hence in the residue field.

For a split pinning, `SplitKillingForm.exists_rootPair` supplies opposite root
vectors with bracket the coroot tangent $H_a$. This tangent acts by two on
the root line of $a$, so it is nonzero. Each vector of the pair is a scalar
multiple of the chosen nonzero vector of its line. The product of the scalars
is nonzero since the bracket is nonzero. Inverting this product gives
`SplitPinning.opposite_bracket` for the chosen vectors. The root string
calculation `SplitPinning.lie_ne_zero` now gives a nonzero bracket for the
summands $a,b$. Its weight is $c$, so it spans the corresponding line.

Finally `Chart.Restricts.closedSubsystem` aligns the tori by
`Chart.Subsystem.placementWith`. The range of the differential of the
resulting inclusion is closed under brackets by `Lie.targetMapLinear_lie`.
`Chart.Placement.support` identifies membership of each ambient root vector
in this range with membership of its index in $R$. Applying
`SplitPinning.root_add_mem` to this range gives $c\in R$.
