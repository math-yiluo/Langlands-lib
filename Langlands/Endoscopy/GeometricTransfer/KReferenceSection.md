# Torus coordinates of a comparison of two normalizing Weil sections

In the real, homomorphic-section setting, the comparison of the two lifts in Mœglin–Waldspurger I.2.2 (p. 31), retained for real K-spaces in I.2.3 (p. 33), motivates taking the ratio in the order source times inverse endoscopic lift. This internal construction works in a common matrix model. It assumes the actions of the sections on the torus and leaves their identification with specific choices of root data to applications.

`ReferenceSection` consists of a continuous homomorphic lift $n$ of the real Weil group to the ambient L-group, commuting with the twist, with specified actions of the lift and the twist on the ambient dual torus. Let $U$ be a normalizing section of an endoscopic datum with the same actions and torus $u$. Write $c$ for its lift and $s$ for the twisted element. Under `U.TorusChart`, `U.comparison` gives coordinates $b$ such that

$$n(w)=u(b_1(w))c(w),\qquad s=u(b_2)\widehat\theta.$$

Indeed, $c(w)^{-1}n(w)$ belongs to the ambient dual group and centralizes the torus, so the chart puts it in the torus. Conjugation by $c(w)$ then puts $n(w)c(w)^{-1}$ there. The second ratio centralizes the twist-fixed angular points, giving the second coordinate by the same chart. Continuous recovery of each character on the torus gives continuity of $b_1$ character by character. Injectivity gives uniqueness by `Represents.unique`.

`comparison_cycle` applies the section comparison equation of `KSectionCoordinates`. The central cocycle disappears after projection when the covering map on dual tori kills preimages of ambient central elements. For a finitely generated cocharacter group `comparison_change` uses the same $n$ and the uniqueness of comparison to show that an angular change divides the projection by the corresponding sign cycle. Both conclusions assume the difference map is induced by $1-\theta$.
