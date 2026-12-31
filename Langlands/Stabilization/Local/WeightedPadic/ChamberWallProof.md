# Extending the chamber wall identities

`chamberWallReduction` proves `ChamberWallReductionStatement`. It deduces `ChamberWallStatement` from standard intertwining on finite coordinate spaces, standard composition and the standard return law. This is a step in the construction for Waldspurger, *La formule des traces locale tordue*, §2.7, p. 39.

Fix a regular parameter $s\in S$. First order the adjacent chambers so that $P$ lies between the base chamber and $Q$. Write $J_T(x)$ and $J'_T(x)$ for the two standard operators between the base and $T$, at auxiliary parameter zero, and put $B_T(x)=J'_T(x)J_T(x)$. Consider the pair

$$
 R(x)=\big(J_Q(x)J_P(x)^{-1},\ B_P(x)^{-1} B_Q(x)\big).
$$

Both entries are continuous at every point of $S$. The fractions there have nonzero denominators and the required maps are invertible. For the inverse of a map between different spaces, fix the equivalence $e$ at the given point. The inverse of a varying $f$ can be written $(e^{-1}f)^{-1}e^{-1}$. The middle inversion is continuous at the identity in the endomorphism algebra, since the space is finite dimensional and complete.

Fix a wall displacement $\delta$ given by `C.shift l` with $l(v)=0$. The modules `AdjacentIntegral` and `GenericWall` give a dense open set $U$ where the adjacent fractions are regular and the standard laws yield common left and right factors at $x$ and $x+\delta$ when both belong to $U$. When both also belong to $S$, cancellation identifies these factors with $R(x)$ and $R(x+\delta)$. The second cancellation places the return factor on the right and requires no scalar action on the inducing representation.

The intersection of $S\cap U$ with its translate by $-\delta$ is dense, since translation is a homeomorphism and $S$ and $U$ are open dense. If $s+\delta\in S$, continuity at the two endpoints and uniqueness of limits therefore give $R(s)=R(s+\delta)$. This also handles points where an adjacent fraction has vanishing denominator. The standard pair formulas identify evaluation at $s+\delta$ with evaluation at $s$ and auxiliary variable $l$. Consequently the first entry of $R(s)$ gives the fixed left equivalence and the second gives the fixed right unit for all such $l$.

The set of $l$ for which $s+\mathrm{shift}(l)\in S$ is a neighborhood of zero by continuity, common to every wall. The adjacency lemma `between_adjacent` gives the required ordering in one direction. In the other direction the two factors are inverted.
