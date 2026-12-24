# The outside operator on induction in connected coordinates

Let $K$ be the open subgroup of index two in $G$, with outside involution $\epsilon$ as in `IndexTwo`. Suppose the full parabolic has Levi $M$ containing $\epsilon$. Choose a continuous group isomorphism $e:X\to K$ carrying the subgroups of a parabolic decomposition in $X$ to the intersections with $K$. The connected Levi in $X$ has coordinates $b:B\to L$. The isomorphism `chartLevi` identifies $B$ with the subgroup $K\cap M$ inside $M$.

`stableChartIso` identifies the restriction of full normalized induction, pulled back along $e$, with `coarseInduction` applied to the restricted Levi representation in these coordinates. Its construction composes `stableIso` with transport of induced functions along the group isomorphism and the unit isomorphism for pullback along $b$. On functions it takes $f$ to $x\mapsto f(e(x))$. This formula gives `stableChartIso_natural` for every full Levi morphism.

Suppose the coordinate automorphisms on $X$ and $B$ are compatible with the parabolic decomposition and correspond to conjugation by $\epsilon$. `chartTransport` then uses the action of $\epsilon$ on each full representation. The lemma `stableChartIso_component` shows that the component operator on the restricted induction corresponds to `LeviCompatibility.induce` of the Levi operator. Indeed, the inverse ambient automorphism also corresponds to conjugation by $\epsilon$, so the evaluation formula for `induce` agrees with `stableIso_epsilon`.

This is an internal change of coordinates for using the terminal component comparison motivated by AGIKMS Appendix B. It applies separately to either parabolic.
