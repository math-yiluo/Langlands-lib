# The first component of the constructed triple

`DescentFirstStatement` isolates (15) and the proof of $u_1=q_1$ in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.7, pp. 893–894. The first component is defined in VII.7.6, pp. 881–883.

Over a number field $F$, use $G$ for MW's $\bar G_{\star,\rm SC}$, $T$
for $\bar S_{\rm sc}$, $I$ for $I_\star(\bar F)$ and $H$ for the ambient
geometric group. The statement allows $G$ affine locally of finite type,
$T$ a commutative group scheme and $I\subset H$ an equivariant inclusion.
Write $A_G$ and $A_T$ for points on $\bar F\otimes_F\mathbb A_F$ and
$\iota$ for diagonal extension. The transported inclusion of adelic torus
points is an equivariant injection $e:A_T\to A_G$. Assume the diagonal
$Z=\iota Z(G(\bar F))$ is central in $A_G$ and lies in $e(\iota T(\bar F))$.
`TwistedElliptic.Adelic.First T` is locally constant first Galois cohomology of
$A_T/\iota T(\bar F)$, with `project` induced by the coefficient quotient.

Let $\pi:G(\bar F)\to I$ be equivariant and suppose the preimage of
$Z(I)$ is contained in the centre. Use the barred $m,\alpha$ of p. 891
and the cochain $\beta$ in the transported coordinates, so
$\iota\alpha(\sigma)=m e(\beta(\sigma))^{-1}\sigma(m)^{-1}$. Write
$\partial Y(\sigma)=Y\sigma(Y)^{-1}$. Assume $\partial Y(\sigma)$ lies
in $\pi(\alpha(\sigma))Z(I)$ and the representative $\pi(j)\zeta Yg$
has boundary in $Z(I)$, where $j$ denotes the simply connected lift,
$\zeta\in Z(I)$ and $g$ is rational. With $x=\iota(j)m$ the conclusion
constructs a locally constant cocycle $\psi$ in $A_T$ such that
$$
e(\psi(\sigma))=x^{-1}\sigma(x),\qquad e(\psi(\sigma)\beta(\sigma))\in Z.
$$
It gives a locally constant cocycle $b$ in the relative coefficients
by projection of $\beta$.

Each `DescentFirst.Place` has compatible evaluation on $A_G$, localization
on $A_T$ and an equivariant injection of the local torus. `Represents`
requires that the localization of an adelic torus class $a$ be represented
by a cocycle whose image in the local cover is the central boundary of
$x_v\xi_v$ for a local torus correction $\xi_v$. Under joint injectivity
of localization on adelic torus cohomology, every such $a$ has
`project` equal to the class of $b$. These local connecting representatives,
the geometric maps and joint injectivity are inputs. The equality in the
relative group is the desired first component comparison.
