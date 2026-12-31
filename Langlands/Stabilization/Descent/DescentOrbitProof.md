# The geometric representative and its local double orbits

`descentOrbit` proves `DescentOrbitStatement`, following Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9 (14), pp. 867–868.

## A single representative

Write $i$ for `ambient.j`. The premise `DescentPrimitiveStatement` gives $g=j(a)i(r)h$ with $h$ fixed. The model laws make $y=z\pi(i(r))$ geometric. Commuting the central correction $z$ with the image of $j(a)$ gives

$$y=\pi(j(a))^{-1}z\pi(g)\pi(h)^{-1}.$$

Since $\pi(j(a))$ fixes $\eta$ and $\pi(g)\cdot d=z^{-1}\cdot\eta$, this expression yields $y^{-1}\cdot\eta=\pi(h)\cdot d$. The right side is Galois fixed by equivariance and the fixedness of $h$ and $d$.

For each $\sigma$ take the geometric $b$ supplied by the factorization premise with $u_\sigma\sigma(i(r))i(r)^{-1}=j(b)$. Put $c=x\sigma(x)^{-1}$. In `inner` the element inducing the action discrepancy is

$$\pi(j(c)^{-1}u_\sigma)\sigma(y)y^{-1}=\pi(j(c^{-1}b))\,\sigma(z)z^{-1}.$$

The last factor is central, so conjugation agrees with that by the image of the geometric element $c^{-1}b$. This uses centrality in the group while allowing $z$ to act nontrivially on the twisted space.

## Local factorization

Write $a_v,h_v$ for the local images of $\pi(j(a)),\pi(h)$. By the place laws, $r_vk_vr_v^{-1}\in I_v$ fixes $\eta_v$ and $r_v\cdot d_v=\eta_v$. Hence $k_v$ fixes $d_v$. Localizing the conjugation identity using $\pi(g)_v=t_vr_vk_v$ gives $t_v\cdot\eta_v=z_v^{-1}\cdot\eta_v$. Thus $z_vt_v$ belongs to the stabilizer in $T_v$ and hence to $I_v$. This proves `torus`.

The lemma `orbit` rewrites the same $y$ at each place as

$$y_v=\big(a_v^{-1}(z_vt_v)(r_vk_vr_v^{-1})\big)\,r_v\,h_v^{-1}.$$

The parenthesized factor belongs to $I_v$ and $h_v^{-1}$ belongs to $F_v$. These factorizations supply all the local conditions in `Model.fibre` simultaneously.
