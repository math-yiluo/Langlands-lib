# Pullback of enveloping centers along affine parameter maps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 462–463, uses the comparison of parameters and compatibility with the actions of the enveloping centers to locate the possible terms of elliptic transfer. `CartanCenterPullbackStatement` isolates the algebraic construction of a center homomorphism from a comparison of parameters. This is a consequence of the shifted Harish-Chandra isomorphism, with the convention of `IsHarishChandraParameter` for Verma weights.

Let $H$ and $K$ be split Cartans in finite dimensional complex Lie algebras $L$ and $D$. For a complex linear $A:H\to K$ and $b\in H^*$ consider the affine map
$$
F:K^*\longrightarrow H^*,\qquad F(\Lambda)=\Lambda\circ A+b.
$$
The following are equivalent.

* `RespectsOrbits` holds. For each $\Lambda$ and each absolute Weyl element $s$ of $K$, the points $F(s\Lambda)$ and $F(\Lambda)$ are conjugate by the absolute Weyl group of $H$.
* There is a unique complex algebra homomorphism $r:Z(U(L))\to Z(U(D))$ satisfying `Realizes`. Whenever $\chi$ has Harish-Chandra parameter $\Lambda$, the character $\chi\circ r$ has parameter $F(\Lambda)$.

Indeed the orbit condition lets substitution along $F$ preserve invariant polynomials. The Harish-Chandra isomorphisms then transport substitution to the centers. Uniqueness concerns the full auxiliary Cartan dual. In a setting with a fixed auxiliary central character one must give an affine map on the full dual to apply this assertion, even if only its restriction to a smaller affine space will be used. Compatibility of a distribution transfer with the resulting map is a separate condition.
