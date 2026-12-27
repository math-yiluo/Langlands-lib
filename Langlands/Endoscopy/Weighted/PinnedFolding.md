# Lifting target reflections by folding

`PinningClasses.PinnedLevi.Folding` gives root data sufficient for the Weyl comparison in `PinnedLevi`. Write $P$ for the source root datum, $P'$ for the target and $\lambda$ for the identification of target characters with invariant characters. The diagram automorphism $d$ of $P$ is required to act on simple roots as in the Tits action, and on characters by pullback under the inverse torus twist.

For each target root $\alpha$ the data give a source root $\beta$, its full orbit $S$ under $d$ (the `SameCycle` condition), and $m\in\{1,2\}$. The roots in $S$ must be pairwise orthogonal. The two required identities are

$$
 \lambda(\alpha)=m\sum_{j\in S}j,\qquad
 \langle\lambda(\chi),\beta^\vee\rangle=m\langle\chi,\alpha^\vee\rangle
 \quad\text{for all }\chi.
$$

The motivation is the norm list in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.6, p. 10, and the use of the fixed Weyl group in I.1.8, pp. 11–12. In applying the list, an orbit of adjacent pairs may be written using the sums of the two roots in each pair, provided those sums are roots forming an orthogonal orbit. For instance, for an $A_2$ pair interchanged by the twist the sum gives a single fixed root. In the doubled case the pullback of the target root is twice the sum, and the coroot of the pair sum evaluates on invariant characters as twice the coroot of either member. This explains using the same factor on the two sides of the calculation. The definition takes the paired formulas and the orbit conditions as input. The module does not classify the orbits or impose the endoscopic selection rule on the dual side.

`orthogonal_product` constructs a Weyl element by induction on a finite set. On inserting a root, its reflection fixes all the other roots, so the action on a weight $x$ becomes

$$
 x-\sum_{j\in S}\langle x,j^\vee\rangle j.
$$

`orbit_product` reindexes this sum by the diagram permutation to show commutation with $d$. For a fixed weight, iteration around the finite orbit shows that all the coefficients agree. In `Folding.comparison`, a word in simple reflections shows that the diagram action intertwines every Weyl element with its image under the Tits action. Faithfulness on characters therefore proves fixedness of the constructed element. Every $\lambda(\chi)$ is fixed by inverse pullback. The two identities turn the correction term on this weight into $\langle\chi,\alpha^\vee\rangle\lambda(\alpha)$, as required.

Thus `Folding.comparison` supplies the hypothesis of `PinnedLevi.lifts` and `PinnedLevi.exists_shifts`. Their other hypotheses, in particular those on the central coordinates and the target classes, remain separate.
