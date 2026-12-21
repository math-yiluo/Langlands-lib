# Comparing splitting-field characters in the dual sharp centre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, pp. 1235–1236, use the exact sequence $(*)$ to detect
ramification. They use it again in X.7.6, p. 1237, to distinguish local
characters. `DualTwist.Statement` gives the coefficient calculation in
both applications.

## The two quotients

Fix a based root datum $D$ of $M$ and a base-preserving automorphism
inducing $a$ on the dual torus $T=\operatorname{Hom}(Y,\mathbb C^\times)$.
Write $Z$ for `dualCentre D`, the annihilator of the coroots of $D$.
Let $K=T^a$ and $N=K^0$, with connected component taken in the evaluation
topology. For $q:T\to T/N$ put

$$
\widehat U=q(Z),\qquad A=q(Z\cap K).
$$

The map `reduced` sends $q(t)$ to $t/a(t)$ **in $T$**, so it retains the
central value prescribed by the twisting character. The statement says
that $A$ is finite and that $u\in\widehat U$ belongs to $A$ exactly when
its reduced value is one. Thus homomorphisms $\chi,\psi:W\to\widehat U$
with equal reduced values have pointwise ratio in $A$.

## The simply connected coordinates

Write $B$ for the simple roots of $D$. These are the simple coroots of
the dual datum, hence form the cocharacter basis for the torus of the
simply connected cover of the dual derived group. In this basis the map
$\pi:T_{\rm sc}=(\mathbb C^\times)^B\to T$ is

$$
\pi(t)(y)=\prod_{i\in B} t_i^{\langle\alpha_i,y\rangle}.
$$

The action $a_{\rm sc}$ permutes the coordinates. `equivariant` reindexes
this product and applies transposition of the two lattice maps to prove
$\pi(a_{\rm sc}(t))=a(\pi(t))$. The subgroup $Z_{\rm sc}=\pi^{-1}(Z)$
is cut out by the dual roots restricted to $T_{\rm sc}$.

Use the presentation following (2) of I.2.7, vol. 1, p. 42, for the
dual sharp centre. In these coordinates `Sharp` is

$$
 (\widehat U\times Z_{\rm sc})/\operatorname{im}(r),\qquad
 r(z)=(q(\pi(z)),z/a_{\rm sc}(z)).
$$

The statement asserts that $\pi(T_{\rm sc}^{a_{\rm sc}})\subset N$,
that $\ker r=Z_{\rm sc}^{a_{\rm sc}}$, and that
$u\mapsto [(u,1)]$ is injective. Consequently triviality on any subgroup
$I\le W$ can be tested after this map, as can equality of two restrictions
to any $H\le W$. In particular the former test applies to inertia.

Here $W$ is any group. Identifying the character of a particular
endoscopic pair with a class in this presentation requires the
endoscopic cocycle construction of I.2.7. Finiteness of the *set of
characters* also needs arithmetic control of the source group.
