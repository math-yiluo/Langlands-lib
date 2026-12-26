# The rational orbit as an open density domain (MW II.1.5)

`Langlands.Endoscopy.Weighted.Unramified.raoDomain_openDensity` proves
[`RaoDomainStatement`](RaoDomain.md) (Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5) at all universe levels
of the statement. Let $F$ be a nonarchimedean local field of
characteristic zero, $G$ a smooth affine group over $F$, $\chi$ a rational
cocharacter with dynamic parabolic $Q_0$, and $X$ in the rational Lie
algebra with $(d\chi(1),X,Y)$ an $\mathfrak{sl}_2$-triple for some $Y$, or
$X=d\chi(1)=0$, together with a nondegenerate symmetric pairing invariant
under the Lie algebra and under $Q_0$. For an injective linear map $i$
from the coordinate space onto $W_2$, the set
$O=\{x:\exists q\in Q_0,\ i(x)=q^{-1}\cdot X\}$ (`raoDomain`) is open, is
carried into itself by a scalar of norm greater than one, and, for every
compatible twisted parametrization, carries the orbit membership and the
density polynomial asserted by the statement.

The proof applies
[`raoDomain_of_inputs`](RaoDomainReduction.md) to three theorems of the
same namespace:

* [`raoGrading`](RaoGradingProof.md) proves
  [`RaoGradingStatement`](RaoGrading.md): $X\in W_2$, the annihilator
  formula $W_n^\perp=W_{1-n}$ for the pairing, the bracket inclusions
  $[W_n,W_m]\subseteq W_{n+m}$, surjectivity of
  $\operatorname{ad}X:W_n\to W_{n+2}$ for $n\ge -1$, and, for each
  $c\neq0$ and $y\in W_3$, a point of $Q_0$ sending $X$ to $c^2X+y$.
* [`raoParabolic`](RaoParabolicProof.md) proves
  [`RaoParabolicStatement`](RaoParabolic.md): $W_0$ is the image of the
  tangent map of the parabolic, $Q_0$ is closed, every point of $Q_0$
  preserves each $W_n$, and its modular character is the inverse
  normalized absolute value of the determinant of its action on $W_0$.
* [`raoForms`](RaoFormsProof.md) proves
  [`RaoFormsStatement`](RaoForms.md): from the pairing, the subspaces
  $W_{-1}\supseteq W_0\supseteq W_2$ and the bracket image at the base
  point, it constructs the polynomial with nonvanishing at the base point,
  the radical criterion, the normalization for an empty coordinate index,
  and the linear action formula.

The reduction page describes how these combine: Hensel's lemma makes
elements near $1$ squares, the slice lemma `orbit_mem_nhds` gives openness
from the surjectivity of $\operatorname{ad}X:W_0\to W_2$, the square
dilates of $X$ give the dilation, and the remaining clauses are the
conclusions of `raoForms` applied with $U=W_{-1}$ and
$\mathfrak p=W_0$.
