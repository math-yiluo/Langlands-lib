# The twisting fibre as a scheme

`TwistingFibreStatement` is the fibre identification of
Mœglin–Waldspurger, volume I, III.2.3 (vii), p. 325, in a chart
given by a rational base point. It works over any field $k$.
The chart identifies $x$ with $x\gamma_0$ in the twisted space.
If $a\in G_{\mathrm{ad}}(k)$ induces the automorphism attached to
$\gamma_0$, then the left and right actions in this chart send
$x$ to $g x\,\operatorname{Ad}(a)y$. We use the action
`IsAdjointQuotient.innerAction` of the specified adjoint quotient
$m:G\to A$. A terminal object $R$ of schemes over $k$ represents
the base, so maps from $R$ are rational points.

Assume $i:G\hookrightarrow H$ is the closed kernel of an fppf
quotient $q:H\to D$, and $\pi:H\to A$ extends $m$ with central
kernel. Given $t\in H(k)$ above $a$, put $d=q(t)$. Then
$j(x)=i(x)t$ exhibits $G$ as the scheme fibre of $q$ above $d$.
The pullback square states this universal property in schemes over
$k$. The formula for $j$ and the equality
$$
j(g x\,\operatorname{Ad}(a)y)=i(g)j(x)i(y)
$$
hold on every test scheme, with the rational points pulled back
along its structure map. The construction of the extension and the
choice of a lift $t$ are separate from this identification.
