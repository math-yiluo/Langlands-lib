# Reducing the obstruction to the first image

`descentAdjustment` proves `DescentAdjustmentStatement` for the local squares and families of `DescentAdjustment`. This is the adjustment in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9 (7), pp. 862–864. The argument keeps the level and preservation laws, the adelic representatives for the second and third images, and the geometric transport formula as hypotheses.

## Cancellation on cycles

For `z : LocalChange P`, `cancel_change` proves the equality
$$
L.q_3(\mathrm{sharp})\,\mathrm{change}=1
$$
before taking classes. The left component of the target is trivial. The middle map of `L.q3` is the identity, so after applying the injective `P.sc` the product at $\sigma$ is
$$
\bigl(g\sigma(g)^{-1}\bigr)\bigl(\sigma(g)g^{-1}\bigr)=1.
$$
This order works in the possibly noncommutative cover. The last map is `L.n`. After applying the injective `L.ι`, `L.twist` gives $c/\theta(c)$ for the sharp contribution. The change contributes $\theta(c)/c$, so this component also cancels.

## Preparing the two families

Given the restricted family $x$ and the second family $y$, `prepare` considers the places $i$ outside $V$ where $f_i(x_i)b_i(y_i)$ has a representative in the designated torus. This set is cofinite. Indeed, outside finitely many places $x_i\in K_i$, so the absorption law supplies $k$ with $f_i(x_i)=b_i(k)$. Torus replacement applied to $k y_i$ then gives the required representative $t$.

Choose $(h_i,k_i)=(1,t)$ on this set. At $i\in V$ choose $(x_i,1)$, since $b_i$ is trivial there. At all other places keep $(x_i,y_i)$. The local products are unchanged everywhere, $h$ has finite support and $k$ lies in the designated tori almost everywhere. For `good_translate`, the condition $k_i=1$ at $V$ lets the pointwise preservation law apply at every place. Integrality follows by intersecting the cofinite sets for preparation, original integrality and preservation by torus representatives.

## Removing the second and third factors

Applying `Subgroup.mem_sup` twice to membership in `imageGroup` gives
$q=q_1(\beta)q_2(s)q_3(t)$. Take adèles $a,b$ representing the last two factors and prepare the associated families. `Places.Transport` supplies an adèle $c$ such that the translated family represents $q\,\operatorname{reduce}(c)$. At each place $a_i b_i$ is the class of the image of the sharp cycle and $c_i$ is the class of the change. Applying `classOf` to the cycle identity gives $a_i b_i c_i=1$. Thus $abc=1$ in the restricted product, and multiplicativity gives
$$
q\,\operatorname{reduce}(c)=q_1(\beta)\operatorname{reduce}(abc)=q_1(\beta).
$$
This proves (7). The rational descent assertion (8) requires further arguments.
