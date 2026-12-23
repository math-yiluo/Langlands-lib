# The additional place restriction for an endoscopic datum

On p. 26 of *A stable trace formula III. Proof of the main theorems*, James Arthur refines the set of places separately for each global datum $M'$. The localization may fail to be elliptic. In a common Euclidean realization `EndoscopicHeights` records
$$
 t=\mathfrak a_{G_v}\subseteq b=\mathfrak a_{M_v}\subseteq b'=\mathfrak a_{M'_v}.
$$
The last space belongs to the datum before adjoining a central torus for an auxiliary extension. `ellipticPlaces` keeps the distinguished indices where $b'=b$.

## Two descriptions of the set

Orthogonal decomposition gives $b=t\oplus(b\cap t^\perp)$ and the same formula for $b'$. Thus equality of the relative subspaces is equivalent to equality of $b,b'$. Given the identification of the local relative character dual with $b\cap t^\perp$ and surjectivity onto the global relative space of dimension $d$, the dimensions satisfy
$$
 d\le\dim(b\cap t^\perp)\le\dim(b'\cap t^\perp).
$$
`rank_criterion` shows that equality of the outside dimensions forces both equalities. `mem_ellipticPlaces_iff` uses the finite-dimensional criterion for bijectivity of `projectRelative` to obtain the second description on p. 26, namely finite places with $\dim(b'\cap t^\perp)=d$.

## Restriction of the stable contribution

The volume calculation follows the supplementary ambient term in the proof of Theorem 7.1(b′) of Arthur, *On the transfer of distributions. Weighted orbital integrals*, pp. 62 and 64–66, especially the argument leading to (7.10). For a strict inclusion $b\subsetneq b'$, orthogonal decomposition gives $b'\cap b^\perp\ne0$. The full descent coefficient `dDescent b t b' t` vanishes by `dDescent_full_zero`.

`EndoscopicHeights.Descent` allows equality of the two Levi spaces directly, or a finite descent expression with the indicated volume coefficients and vanishing of the remaining factors on proper groups. `Descent.vanish` kills its ambient term by the volume calculation and all other terms by that proper-group input. `ParabolicTerms.auxiliarySum_elliptic` removes the resulting zero summands of (2.9) separately for each datum while preserving its weight and all ordinary complementary factors.

The descent expansion is an explicit hypothesis for the localized arguments. The cited regular calculation explains its coefficient and the role of the proper terms. No realization of the height spaces for specific endoscopic groups or extension of a descent identity to singular arguments is asserted here.
