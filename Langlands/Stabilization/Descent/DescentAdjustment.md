# Moving the obstruction into the first image

`DescentAdjustmentStatement` is the reduction in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9 (7), pp. 862–864. It uses the local complexes of `DescentSquare` and the embedding of the simply connected torus from `DescentSquare.Ambient`.

## Local signs

Use common coordinates after transport by the chosen conjugation. In `LocalChange`, `g` represents the local conjugator and `c` the torus factor of the product of the two moving elements. The class of the latter product in the sharp group is represented by `sharp`, with components $g\sigma(g)^{-1}$ in the cover and the projection of $c$ in the torus. The localized correction `change` has components $\sigma(g)g^{-1}$ and $\theta(c)/c$ in the corresponding embeddings. The first conclusion says that applying the third map of complexes to `sharp` gives the inverse of `change` on cycles.

## Adjusting the two families

`Places` uses `G` for local rational points with integral subgroups `K` and `C` for the sharp compact factors, extended over the selected places $V$ with trivial contribution there. The maps `f` and `b` give the local classes in the target of the square. The sets `torus` encode representatives in integral tori. In the application `allowed` specifies the prescribed orbit at $V$ and the unramified condition elsewhere, and `integral` gives the adelic condition almost everywhere.

`Laws` gives the local replacement and preservation properties used on pp. 862–863. For almost all places the image of `K` can be absorbed in the second factor and each second factor can be replaced by a torus representative. The conclusion produces $h$ of finite support and $k$ trivial at $V$ and in these tori almost everywhere, preserving the product of the two local classes at every place.

## Global reduction

The three maps $q_i$ have common target $Q$. The second and third images are assumed to admit representatives given by the two local maps and a common reduction of the restricted product. The relation `rep` allows auxiliary choices in associating a class to the family $d$. `Transport` supplies the formula for the new class as the old class times the reduction of the localized correction, with the local cycle representatives just described. It models the geometric transport of the pairs and cocycle on pp. 863–864.

Starting with a good family representing $q\in Q_0=\operatorname{im}(q_1)\operatorname{im}(q_2)\operatorname{im}(q_3)$, the conclusion produces prepared movers and $\beta$ such that the translated family is good and represents $q_1(\beta)$. Local geometric transport, the integral subgroup comparisons and the adelic representative hypotheses remain inputs. Existence of a rational class from this last condition is the separate assertion (8).
