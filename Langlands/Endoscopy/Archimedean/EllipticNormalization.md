# Normalization of elliptic parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, parametrize the elliptic classes by a class with trivial character on $A_{\widetilde G}$ and an imaginary twist. `EllipticNormalizationStatement` expresses this parametrization for the lifts of `EllipticParameter`, using `NormalizerLift.Conjugate` to express equality of classes.

Fix a minimal parabolic pair $P_0$ and a twisted space $B$ over a real reductive group $G$. The hypotheses on $B$ and its height $H$ used in this statement are as follows.

* Each automorphism $\operatorname{ad}(\gamma)$ of $G$ is continuous. This real-group hypothesis is separate from the algebraic torsor axioms of `TwistedSpace`.
* `Height.SplitCoordinates` holds. Thus $H$ identifies the fixed split central subgroup with the real locus in $\mathbb C^n$ as sets.

For each elliptic lift $p$ relative to $P_0$, multiplication by a phase followed by any imaginary twist preserves ellipticity. There exist a lift $q$ satisfying `IsEllipticZero` and an imaginary vector $z$ such that $p$ is conjugate to $q_z$. If $p$ is also conjugate to $r_t$ for another normalized lift $r$, then $z=t$ and $q$ is conjugate to $r$. The phase remains part of the normalized class.

Here ellipticity uses the commutant formulation of `FullCommutant`. The statement concerns parameters and does not assert the classification of twisted characters or construct the normalized intertwining operators of the R-group.
