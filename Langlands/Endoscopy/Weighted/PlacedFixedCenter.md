# Character equations of a fixed centre in ambient coordinates

For a `DualTorusPlacement` $i$ of $E$ in $D$, write $q:Y_D\to Y_E$ for
the surjection `i.characters`. This places the dual torus on complex
points. No embedding of the whole dual group is required. Let a group
$\Gamma$ act on the based
datum of $E$ via $s$. Put
$$
R=\langle\check\alpha_E\rangle_{\mathbf Z},\qquad
N=R+\langle y-\gamma y\mid y\in Y_E,\ \gamma\in\Gamma\rangle_{\mathbf Z}.
$$
Here the left action on $Y_E$ uses the inverse coweight equivalence.
`i.fixedEquations s` is $q^{-1}(N)$. Taking an inverse image includes
the equations from the kernel of $q$ even when $E$ has smaller torus rank.

`PlacedFixedCenterStatement` asserts that the placed centre and its
placed fixed subgroup are respectively the annihilators of $q^{-1}(R)$
and $q^{-1}(N)$ in the dual torus of $D$. These are the equations from
`dualCentre` and `LocalDuality.pinnedFixedCentre`, expressed using
surjectivity of $q$. No action on $D$ is needed.

Let $X$ be the integral image of $Y_E$ in $Y_{E,\mathbf Q}/N_{\mathbf Q}$
as in `FixedCenterCharacters.X`. The statement also asserts that
`i.fixedRestriction s`, the composite of $q$ with the projection onto
$X$, is onto with kernel the saturation of $q^{-1}(N)$. Precomposition
by this restriction defines `i.fixedEvaluation s`. It is asserted to be
injective on $\operatorname{Hom}(X,\mathbf C^\times)$ with image the
identity component of the placed fixed centre, using the evaluation
topology in `dualNeutral`.

The formula for $X$ specializes to the one for
$X^*(Z_{\widehat{M'_\epsilon}}^{\Gamma_F,0})$ after (20) in
Waldspurger, §6.3 p. 170. The ambient inverse images and evaluation map
give the corresponding subgroup description by the lattice saturation
principle of `DualNeutralAnnihilatorStatement`.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§6.3 p. 170, from the definition of $(1-\Gamma_F)(A)$ through the
definition of $S_1,S_2$.
