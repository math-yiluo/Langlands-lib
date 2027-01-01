# The inertia criterion for twisted global descent

`descentInertia` proves [DescentInertiaStatement](DescentInertia.md), the
pointwise calculation in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.6.4 (4), pp. 842–843. The statement assumes the
lifts at inertia and the preconnectedness of the fixed sets in the cover.

Fix a finite place $v$ outside $V$ and $w$ in its inertia group. Write $u$ for
the image of $w$ in the global Weil group. Choose the given `InertiaLift` at
$w$ and put

$$
a=s'x\tau(x)^{-1},\qquad b=t'\sigma(x)x^{-1}.
$$

The factor $x\tau(x)^{-1}$ implements the coboundary of pp. 838–839.
Indeed, since $\sigma$ commutes with $\tau$, the two sides of
$t'\tau(t')^{-1}=\sigma(s')s'^{-1}$ acquire the same factor
$\sigma(x\tau(x)^{-1})(x\tau(x)^{-1})^{-1}$ under the adjustment. Thus
`adjusted` gives $b\tau(b)^{-1}=\sigma(a)a^{-1}$. Apply $j$ to
$a\tau(b)^{-1}=b^{-1}\sigma(a)$. Since $n$ acts on $j(A)$ by $\sigma$ and
$\theta(n)=n$, the element $y=j(b)^{-1}n$ satisfies
$j(a)\theta(y)=y j(a)$ (`fixed_lift`).

By equivariance of $\pi$ and the centrality of $s\pi(j(a))^{-1}$ in the dual
group, the whole fixed set maps into the centralizer of $s\widehat\theta$
in that group. The image is preconnected and contains $1$, so it lies in the
identity component (`image_mem`). By `EndoscopicDatum.dual_eq` this component
is the dual group of the datum. It also contains the identity component of
the twist-fixed subgroup of $T$, since $T$ lies in the ambient dual group
and $s$ centralizes $T$. Hence `InertiaLift.first` puts the first factor and
`image_mem` the second factor of

$$
\bigl(t(u)^{-1}\pi(j(b))\bigr)\pi(y)=t(u)^{-1}r(u)
$$

in the dual group of the datum. The equality uses $\pi(n)=r(u)$.

Writing $m=t(u)^{-1}r(u)$, `section_mem` therefore gives $(m,1)$ in the
global endoscopic subgroup. By hypothesis $(m,u)$ belongs to it as well.
Thus $(m,1)^{-1}(m,u)=(1,u)$ is in the same subgroup. Localization
pulls this subgroup back along the Weil map, so $(1,w)$ belongs to the local
subgroup, as required by `Triplet.UnramifiedOutside`.
