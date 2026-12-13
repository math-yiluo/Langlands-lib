# Tempered trace vanishing for admissible inductions

`UnitaryCentralCharacter.onSubquotient` gives a smooth subquotient the same
unitary central character as the ambient smooth representation. Indeed the
scalar action restricts along an injection and descends along a surjection.

For a totally disconnected locally compact Hausdorff group,
`IsTemperedModCenter.of_isSubquotient` proves that an admissible smooth
subquotient of a tempered representation is tempered for the same measure on
the quotient by the center. Write the subquotient as the target of
$A\hookleftarrow B\twoheadrightarrow D$. Lift a vector in $D$ to $B$ and
pull its smooth dual partner back to $B$. Extend the latter to a smooth
functional on $A$ by exactness of smooth contragredients for groups with
cofinal compact open subgroups. Intertwining gives equality of the coefficient
norms on the central quotient and hence the required $L^{2+\varepsilon}$ bounds.

`KPTemperedTraceVanishing.tempered` applies this result to the irreducible
subquotient furnished by `Character.exists_irreducible_subquotient_distribution_ne_zero`.
Thus vanishing on irreducible admissible tempered characters implies vanishing
on every admissible tempered character, even without finite length.

For a second countable group, `KPTemperedTraceVanishing.induced` applies
`Induction.induced_distribution_eq_zero_of_unitaryTwists` to induction from
a closed cocompact subgroup $P$. Fix an admissible representation of $P$ and
a character $\chi$ with open kernel trivial on compact subgroups. Suppose
induction after twisting by any unitary character trivial on $\ker\chi$ is
tempered for the chosen Haar measure on the central quotient. Haar invariance
of temperedness and the preceding result give trace vanishing for all those
inductions, so continuation gives vanishing for induction after twisting by
$\chi$ as well. The temperedness assumption on the unitary twists is an input.
