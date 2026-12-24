# Degree minus one operators on geometric stalks

Let $Y$ have Noetherian underlying space and let $y\in Y$. Fix an algebraically closed field $K$ of characteristic different from $\ell$ and a morphism $h\colon \operatorname{Spec}K\to Y$. Assume the coefficient fibre functor at $y$ is naturally isomorphic to pullback along $h$ followed by evaluation over $K$. This assumption is available by definition of `fiber` for the chosen algebraic closure of the residue field, and allows other realizations too.

For a bounded constructible complex $B$ over the point let $G_m(B)$ be the space of maps from the derived unit shifted by $-m$ to the underlying complex. This is `pointDbGrade`. Given $b\colon B\to B[-1]$, `pointCapMap` sends $G_m(B)$ to $G_{m-1}(B)$ by postcomposing with $b$, shifting the resulting map by one and cancelling the shifts of the target. The source identification in `pointShiftUp` uses `gradedHomShift`.

`CapStalkComparisonStatement` asserts that one can choose natural linear isomorphisms from the ordinary degree $m$ stalk functor at $y$ to $G_m\circ h^*$ simultaneously for all $m$, with the following compatibility. For $g\colon Y\to X$, a comparison $\theta$ of the coefficient fibre at $x\in X$ with that at $y$ after pullback, and a bounded constructible complex $A$ on $X$, denote the composite of `compareStalk` and the chosen identification by $u_m$. Every morphism $f\colon g^*A\to(g^*A)[-1]$ satisfies

$$
u_{m-1}\circ\operatorname{localCapMap}(f,m)
 = \operatorname{pointCapMap}(h^*f,m)\circ u_m,
$$

where $h^*f$ includes the shift constraint. The choices are independent of $g,\theta,A,f$. No prescribed formula for each individual $u_m$ is asserted.

This comparison isolates a step of the stalk argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, printed pp. 125–126. It permits the same change of coordinates for all cap generators over a fixed local base. It does not identify a geometric trace with the cap product.
