# Rational motion in a full-rank root subsystem

`facetExtensionStatement` proves `FacetExtensionStatement` by applying `facetExtension_of_pieces` to `subsystemBounds` and `restrictedHeightStatement`. The two charts share their torus. Write $M$ for the subgroup chart, $C$ for the ambient chart and $i$ for the inclusion. For two solutions $v,w$ of the ambient position equations and a rational point $m$ of the subgroup, the conclusion is

$$
C.\mathrm{Carries}(v,w,i(m))\quad\Longleftrightarrow\quad M.\mathrm{Carries}(v,w,m).
$$

Each motion condition compares the Lie filtrations at all rational depths and prescribes heights on rational characters.

Suppose first that $i(m)$ carries $v$ to $w$. Restriction of the ambient bounds along the differential gives the subgroup bounds. For a rational character of the subgroup, subtract the value of $w-v$ on its torus restriction from its valuation height at $m$. This difference defines a rational additive functional $\delta$. By `restrictedHeightStatement` there is a transport-invariant rational direction $c$ killing every subgroup root and realizing $\delta$ on the restricted characters. Hence $w+c$ still solves the position equations, the subgroup bounds at $w+c$ equal those at $w$, and the corrected subgroup heights hold. Thus $m$ carries $v$ to $w+c$.

Apply `subsystemBounds` to this corrected motion. Comparing the resulting ambient bounds with those at $w$ and using invertibility of the adjoint action gives identical filtrations at $w+c$ and $w$. By `Chart.splitBound_eq_iff`, $c$ vanishes on every ambient root. Comparing the two height formulas for ambient characters also gives zero on their torus restrictions. The lemma `SubsystemMotion.eq_zero_of_invariant` now forces $c=0$. This proves the required subgroup heights at $w$.

Conversely, suppose $m$ carries $v$ to $w$. The ambient character heights follow by restricting each character along $i$. The ambient bounds are exactly `subsystemBounds`, which specializes the comparison between two charts to the identity change of chart. Together these give the ambient motion.
