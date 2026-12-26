# Outside-place normalization in VII.7.8

`DescentFactorsStatement` isolates the change of normalization between
(7) and (8) of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.8, pp. 897–898. The rule for comparing two local
normalizations is the calculation in VII.7.4, p. 877.

At each place $w$ outside $V$ use the hypotheses of `DescentCompact`.
Write $K_0$ for `level (j star)` and $K_y$ for `level (y * j h)`.
These are the old and transported subgroups on the simply connected cover.
In `DescentFactor`, fix the endoscopic argument of the transfer factor and
a matching element $x$ with $\Delta_{K_y}(x)\ne 0$. For every rational
stabilizer element $m$, take the specified lift $a_m$ of conjugation by
$i j(m)$. Assume the transport and covariance laws
$$
 \Delta_{a_m K_0}(a_m x)=\Delta_{K_0}(x),\qquad
 \Delta_{K_y}(a_m x)=\omega_{\bar H}(i_{\rm ad}m_{\rm ad})^{-1}\Delta_{K_y}(x).
$$
Here $a_m K_0$ means the image subgroup. Values of the function of subgroups
away from the indicated normalizations have no role. The local factors,
matching point, action and these laws are inputs.

The first conclusion supplies at each place an $m$ satisfying `Transports`
and identifies $\Delta_{K_0}(x)/\Delta_{K_y}(x)$ with the inverse character
above. Indeed (7) identifies the subgroups, since membership downstairs
after projecting from the cover is independent of which lift is used.
The two local laws then compute the ratio in the order needed for the
change **at** $V$.

`DescentOutside` uses an arbitrary index type for the outside places. It
requires finite multiplicative support for the four families of character
values on $h[y], h_\star, i_{\rm ad}, g$ there. The ratios likewise have
finite multiplicative support. Their product `change` is
$$
 \omega(h_\star)\omega(h[y])^{-1}
 \omega_{\bar H}(i_{\rm ad}^{V})^{-1}\omega(g^{V})^{-1},
$$
where superscript $V$ denotes the outside part. This follows by substituting
the local character identity of `DescentCompactStatement` before taking the
product. Applying this scalar to the matching rows at $V$ requires the
separate normalization rule relating those rows to the local factors.
