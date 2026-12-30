# Geometric representatives of cuts on the common grades

This is a consequence of the split bounds in [FacetBase](FacetBase.md),
the coordinate reduction in [FacetReduction](FacetReduction.md) and
the filtration in [FacetIwahoriHecke](FacetIwahoriHecke.md). It applies to all
rational depths and arbitrary second points. No relation between fields is needed.

For a vector $X$ in the rational lattice at $(v,d)$, write $X_Ω$ for its
geometric extension. `Chart.Coordinates.mem_filtration_iff` identifies the
condition that the leading term belongs to the cut for $(y,s)$ with

$$
X_Ω = Y + Z, \qquad Y \in L_Ω(y,s), \qquad Z \in L_Ω(v,d')
\quad\text{for some } d'>d,
$$

where $L_Ω$ denotes `Chart.splitBound`. In fact, on a root coordinate the
condition is that the residue vanish whenever $d-v(α)<s-y(α)$. The analogous
toral test uses $d<s$. To construct $Y$, keep exactly the coordinates for
which the second threshold is at most the first. Vanishing of a residue
is equivalent to a strict valuation bound. Thus the discarded part satisfies
strict bounds at $(v,d)$. A common increase in depth suffices by finiteness
of the roots and an integral basis of characters. The basis bounds extend to
all characters by `FixerTopology.le_ord_of_basis`. Conversely the ultrametric
inequality for the sum gives a strict bound in every coordinate with increased
threshold. Neither summand has to descend to a rational vector.

`Chart.Coordinates.GradedTranslation.filtration_iff` lifts the given grade
element through the surjective leading map. A graded translation carrying the
second bounds as well carries both summands, and its geometric adjoint is
surjective with inverse given by the inverse group element. This proves the
equivalence on the two leading terms. `GradedTranslation.sends` applies the
equivalence to every position using a lift. `Inherited.At.red_mem_borel` uses
it for a point fixer element fixing every position in the specified alcove,
with the action induced by reduction on all grades.
