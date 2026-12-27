# The hyperspecial unit for the neutral centralizer

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §7.2 and Corollary 7.3, p. 387.

Let $K$ be the integral points of the reductive model and $g$ a good integral point in the sense of `IsGoodIntegralPoint`. Let $y$ be stably conjugate to $g$ in the sense of `StableViaNeutral`. Put $I=G_g^\circ(F)$ and $J=G_y^\circ(F)$, using the images in $G(F)$ of the given closed neutral representatives.

`NeutralUnitStatement` gives closedness of $J$ in the canonical topology and identifies $J=tIt^{-1}$ for every rational $t$ with $t^{-1}yt=g$. It asserts `UnitOrbitalValue` for $J$, with the ordinary conjugation action. The function on $J\backslash G(F)$ induced by $x\mapsto 1_K(x^{-1}yx)$ is integrable for compatible quotient and regular Haar measures, with the measure on $J$ also right invariant. If $t$ exists its integral is
$$
\frac{dg(K)}{dj(\{j\in J:t^{-1}jt\in K\})}.
$$
Otherwise the function vanishes identically. In particular if $dg(K)=1$ and the denominator is normalized to one for a rational conjugator whenever one exists, the integral is one for the rational class of $g$ and zero for all other classes in its stable class. This normalization expresses transport of the unit mass of $I\cap K$.

The ratio records the double coset calculation in the proof of Corollary 7.3 before normalization. The neutral subgroup in the quotient allows the full centralizer to have components.
