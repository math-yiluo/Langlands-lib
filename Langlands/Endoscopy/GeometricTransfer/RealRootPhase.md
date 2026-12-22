# Signed phases on real elliptic root lines

This is the analytic calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.13, pp. 104–105, with the sign convention of pp. 101–102. It proves the smooth extension for each entry of the table on p. 105. The identification of the root data of a given endoscopic diagram with that table is a separate geometric assertion.

## Coordinates

For a representative of a pair of opposite indivisible restricted roots put $x=i\alpha_{\rm res}(X)\in\mathbb R$. Write $u=(N\alpha)(\nu_\eta)$, $s=(N\widehat\alpha)(s_{\rm end})$, and $n>0$ for the orbit length. Then `value` is $v=u\exp(-inx)$. We use $a=i$ and $\chi(z)=z/|z|$ on nonzero complex numbers.

`Root.sourceSign` is $\operatorname{sgn} x$ for $u=1$ and $\operatorname{sgn}(2x)$ for a type two root with $u=-1$. It is one otherwise. The inverse target sign `targetSign` uses $nx$ for type one with $u=s=1$, $2nx$ for type two with $u=\pm1$ and $s=1$, and $nx$ for type two with $u=1$ and $s=-1$. At all other entries it is one. The inverse of a sign on the regular set is the same sign.

`inverseII` is one for $s=1$. Otherwise it is $\chi(i/(v-1))$ for type one, $\chi(1/(v+1))$ for type two with $s=-1$, and $\chi(i/(v^2-1))$ for the remaining type two cases. `term` is the product of these three contributions.

## Removal of the singularities

The proof of `simple_zero` uses the holomorphic divided difference. If $f(0)=0$ and $f'(0)\ne0$, the function $h(z)=f(z)/z$ extends holomorphically with $h(0)=f'(0)$. On the punctured real line

$$\operatorname{sgn}(x)\chi(a/f(x))=\chi(a/h(x)).$$

The right side is smooth on a neighbourhood of zero for $a\ne0$ since taking the norm is smooth off zero. `simple_value` verifies the derivative condition for the exponential difference. For the squared expression `square_value` replaces $u,n$ by $u^2,2n$.

`Root.extends_term` splits on the type and the two root values. Two signs cancel because their arguments differ by a positive multiple. A single sign cancels a simple zero by the preceding calculation. In the other cases either the expression is constant or the denominator is nonzero at the origin. `Root.extension` provides one smooth neighbourhood and agreement where the source root is regular. It includes the origin whenever `Root.wall` is false, by `smooth_off_wall`.
