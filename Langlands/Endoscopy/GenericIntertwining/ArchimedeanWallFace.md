# The common face of chambers separated by one root line

For the rank-one comparison of AGIKMS v3, Appendix A.6, let $w$ be a Weyl lift from $P$ to $Q$ with representative $1$. Suppose its inversions are nonempty and belong to $\mathbb R\alpha$, and let $H$ be trace-dual to $\alpha$. `Wall.exists_refinements` produces a parabolic pair $L$ and a pair $T$ in its zero Levi. The refinements of $L$ by $T$ and its opposite agree in split part and Lie nilradical with $Q$ and $P$, respectively. The inner split component is contained in $\mathbb R H$. This supplies the geometric data for `Refines.chart`.

The construction uses the regular elements $X$ of $P$ and $Z$ of $Q$, viewed in the same split component. Choose any inversion $\beta$. Then

$$Y=-\beta(Z)X+\beta(X)Z$$

is a positive combination on which every inversion vanishes. These properties define `FacePoint`. Signs of the other roots put $Y$ in both closed chambers. The proof only uses proportionality of the inversions, so it also applies to a line containing multipliable roots.

Take $L$ to be the coarsening at $Y$. Every split vector killing all inversions belongs to the split component of $L$. Indeed the centralizer of $Y$ in the Lie algebra is the sum of the root spaces with root vanishing at $Y$, and each nonzero such root or its negative is an inversion. To prove that an inner split vector belongs to $\mathbb R H$, test it against each functional annihilating $H$. Its trace dual kills all inversions by symmetry of the trace form. It therefore belongs to the outer split component and is trace-orthogonal to the zero Levi Lie algebra.

The parabolics induced in the zero Levi have regular elements obtained by subtracting the outer split projection. Because $Y$ belongs to the outer split component, these projected regular elements lie on opposite rays. The positive eigenspace formula gives equality of the Lie nilradicals after taking the opposite of one of the pairs. The closed chamber refinement formulas now give the two asserted refinements. This is an internal derivation from the root decomposition, trace form and parabolic restriction in stages.
