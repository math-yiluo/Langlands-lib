# Lifting from a specified set of distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.8(2) and II.2.9(2), pp. 271–273, compare weighted integrals on a set $D$ of equisingular distributions with their values on distributions supported at the center. One uses the ordinary germ $u_0$ in the source Levi space.

`nearIn A p C D` restricts the geometric distribution filter at `C` to `D`. Thus an eventual assertion holds on all of `D` supported in some neighborhood of `C`. `HasGermLifts A p C D H u₀` requires that for each $\tau\in H$ and each neighborhood in the unrestricted filter there be $\gamma\in D$ in that neighborhood with $u_0(\gamma)=\tau$. No fixed choice of lift needs to belong to every neighborhood.

For II.2.8 the subspace $H$ is the full geometric space at the center. For II.2.9 it is the stable part. The examples of strongly regular support in the source rely on ordinary and stable lifting as in `OrdinaryShalikaLaws` and `StableGermLaws`.
