# Conjugacy and the character coordinates of the comparison at one

`SystemTransportLaws` isolates a choice of coordinates in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.9. The system compatibility (2) and the projected coefficient (3) are on p. 209. The proof of (4) on p. 210 introduces the comparison quotient. Cancellation along positive rational rays on p. 211 gives the family at one used in (5). The result here is a consequence of this cancellation in the common split space $a$.

Write $X$ for the nonzero restrictions of the union of the scaled and ordinary centralizer roots at a point. For each $\alpha\in X$ form the difference of the two vectors in the convention of (3),

$$v(\alpha)=\sum_{\beta\in T,\ \beta|_a=\alpha}\operatorname{pr}_a\rho(\beta)
-\sum_{\beta\in U,\ \beta|_a=\alpha}\operatorname{pr}_a\tau(\beta).$$

The comparison quotient at one on a chamber $P$, with $\lambda=i\Lambda$, is represented in the chosen rational character coordinates by

$$\exp\left(\frac{i}{2}\Lambda\left(\sum_{\alpha\in X,\ \alpha>_P0}
\log\left|\sum_j |\chi(\alpha)_j|\right|_F\ v(\alpha)\right)\right).$$

The inner absolute values are the usual ones on rational numbers. The outer absolute value is residue-normalized after embedding the positive rational content into $F$. Positivity means that the restriction lies on a positive rational ray through a restriction from $P$. For the family `twistedComparisonAtOne`, the scalar `leviCorrection` at a Levi flat is the regular zero value of the chamber sum with inverse $\theta$ factors for the corresponding root subsystem.

Under `RootsMatch` at both points, equality of $X$ and equality of $v$ on $X$ give identical comparison families at one and identical scalar functions. The two finite coordinate index types need not coincide. `RestrictionTransport` requires a bijection on the indicated root sets preserving restrictions and projected vectors. Separate such bijections for the scaled and ordinary data imply equality of $X$ and the projected differences. Applied on rational conjugacy orbits, they imply `ClassInvariant` for the geometric extension. Existence of those root identifications from group conjugacy is an input to this criterion.
