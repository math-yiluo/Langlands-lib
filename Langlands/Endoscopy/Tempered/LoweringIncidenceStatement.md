# Incidence at the projected sum of opposite simple root vectors

`Langlands.Endoscopy.Tempered.LoweringIncidenceStatement` is a consequence
of the classical orbit comparison in `ClassicalOppositeStatement`. Its
purpose is to use the orbit identity (‡) in Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, *Local Intertwining Relations and Co-tempered A-packets of
Classical Groups*, arXiv:2410.13504v3, Appendix D.5, pp. 190–192, in a
criterion involving closures in the local field topology.

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ a
separable closure, and $\pi:M\to G$ a morphism of affine group schemes
locally of finite type over $F$. Write $f=d\pi$. Fix a rational splitting
of $M$ with simple root vectors $X_j$. Suppose that $Y_0$ is rational
and over $K$ equals a sum of negative simple root vectors $y_j$ satisfying
$[X_j,y_j]=H_j$, where $H_j$ is the differential of the simple coroot.
For a rational Lie algebra element $N$ of $G$, the conclusion in each
of the three cases is

$$
 fY_0\in\overline{\{s^{2n}\operatorname{Ad}(g^{-1})X
             \mid n\in\mathbb N,\ g\in G(F)\}}
 \quad\Longleftrightarrow\quad
 N\in\overline{\{s^{2n}\operatorname{Ad}(g^{-1})X
             \mid n\in\mathbb N,\ g\in G(F)\}}
$$

for every $s\in F^\times$ and every rational $X$. No contraction
hypothesis on $s$ is needed.

The three implications retain the coordinate hypotheses of
`ClassicalOppositeStatement`. An injective matrix map on the rational
Lie algebra of $G$ and a linear matrix map over $K$ on the Lie algebra
of $M_K$ must agree along $f$ after extension of scalars and the
indicated change of basis. A bijection of simple indices identifies the
images of the $y_j$ with the specified negative simple matrices.

* In the split B and C models, $N$ maps to a torus conjugate of the sum
  of the negative simple matrices or to the sum with the reciprocal
  `simpleTrace` coefficients. Torus conjugation must lift to $G(F)$.
* In the even special orthogonal model, $N$ maps to half the rational
  shift. The comparison uses `changeBasis` at a square root of the
  discriminant parameter, and the rational `evenPoints` conjugations
  must lift to $G(F)$.
* In unitary coordinates over a field embedded in $K$, the specified
  matrix is `UnitaryRegular.opposite`. Here the two representatives
  already agree in the given coordinates.

The criterion works with the given $Y_0$ and $y_j$. It does not require
choosing a new representative when testing different orbits.
