# Matrix coordinates for the endoscopic equation

Fix a matrix chart with dual representation $R$, Weil section $\sigma$ and twist matrix $t$. Write $A$ for the automorphism of the pinned L-group extending the dual twist and fixing the Weil section. The coordinates of $x=(g,w)$ and of a twisted dual element with left coefficient $s$ are
$$
\operatorname{entry}(x)=(R(g)\sigma(w),w),\qquad
\operatorname{twistedEntry}(s)=R(s)t.
$$
`MatrixDatumStatement` asserts that $sA(x)s^{-1}=a(w)x$ holds in the pinned semidirect product exactly when conjugation by $(R(s)t,1)$ multiplies the matrix coordinates of $x$ on the left by $(R(a(w)),1)$. On a real component the left side of the pinned equation is `dualAd` in `KDual`.

For an endoscopic datum with reference cocycle $a$, `MatrixChart.Describes` recovers a unique pair $(s,b)$ with twisted element $R(s)t$ and actual cocycle $R(b)$. The cocycle $b$ represents the class of $a$, and the pinned equation with $b$ holds throughout the inverse image of the datum subgroup. Replacing $a$ by a cohomologous reference cocycle yields an equivalence of types of data preserving the subgroup, the twisted element, the actual cocycle and each witness of equivalence of data.

This translates the conjugation and equivalence conditions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.5, pp. 8–9, into the coordinates of `Data.EndoscopicDatum`. It uses the faithful chart and the identification of central cohomology in `MatrixCentre`. This statement concerns the dual side and does not construct the quasi-split group.
