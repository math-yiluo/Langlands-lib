# Comparing the three coordinates of a lifted triple

`descentReverse` proves [DescentReverseStatement](DescentReverse.md).
It identifies the second coordinate from local pairs and deduces
$\ker q_0\subseteq\operatorname{im}q_\infty$ under the stated lifting
and localization hypotheses. The argument uses the coordinates of
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.6, p. 883 and the reverse inclusion in VII.7.7,
pp. 890–894 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## Realizing the second coordinate

Suppose `A.Represents f q₂` holds. It gives a restricted product element
$d$ of class $q_2$ and at each place a factorization
$f_v=c_v(z_v)\pi_v(y_v)$ with a cycle $t_v$ satisfying
`IsPair zᵥ 1 yᵥ 1 tᵥ`. The image of the class of $t_v$ in the local
torus complex is $d_v$.

To apply [descentSecondComponent](DescentSecondComponentProof.md),
`compare_second` builds a second `Choice` with fixed quotients $f_v$.
Both global factors and every compact lift are $1$. The other local
factors are $z_v^{-1}$ and $y_v^{-1}$. Centrality of $c_v(z_v)$ gives
$$
1=c_v(z_v^{-1})\pi_v(y_v^{-1})f_v
$$
in `inverse_factor`. The same cycle $t_v$ works in `inverse_pair`.
Indeed, the image of its cochain under the local centre map is
$y_v\sigma(y_v)^{-1}$. Since this element is central, conjugating it by
$y_v^{-1}$ leaves it unchanged and gives $\sigma(y_v^{-1})y_v$, as
required for the inverse lift. The other entry is $1/z_v^{-1}=z_v$.

The new choice thus has value $d$ componentwise and inherits integrality
almost everywhere from $d$. For any choice with fixed quotients
$f_v\pi_v(h_v)g_v$, where $h_v$ is fixed locally and $g_v$ is the image
of a single global fixed point $g$, the first conclusion of
`descentSecondComponent` gives the same class $q_2$. Here $f_v$ and $g$
correspond to the book's $g_v$ and $g'$ on p. 894.

## Recovering a kernel class

By surjectivity of the quotient map, `cover_kernel` can start with any
triple $q$ projecting into $\ker q_0$. The lifting hypothesis supplies
compact representatives $k_v$ of $q_{3,v}$ and a representative $r$
using those same $k_v$, together with `DescentReverse.Lifts`.

Write $J=D.j(\pi(j)\zeta)$ and $y=JYg$ for the global factorization in
these data. In `compare_lifts`, rewriting the central boundary condition
on $y$ allows [descentFirst](DescentFirstProof.md) to be applied. Its
cocycle in the relative coefficients agrees pointwise with the given
projection of $\beta$. The comparison of the supplied adelic torus class
by joint injectivity of localization therefore gives $u_1=q_1$ in
`Adelic.First T`.

At each place, (14) on p. 892 takes the form
$Y_v=i_vk_vf_v\pi_v(h_v)$. Localizing $y=JYg$ and cancelling the common
left factor $J_vi_vk_v$ in the decomposition of the choice gives its
fixed quotient $f_v\pi_v(h_v)g_v$ (`factor_cancel`). Hence $u_2=q_2$
by the first part. Finally $u_{3,v}=\kappa_v(k_v)=q_{3,v}$ for every
$v$, so `C.triple r` equals $q$ before projection. The assumed formula
for $q_\infty$ on `C.cls r` identifies its image with the original
kernel class. The construction of the lifts and the formula for the map
on classes remain hypotheses.
