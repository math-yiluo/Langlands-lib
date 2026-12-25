# Proof of the adelic density implication

`adelicDensity` proves `AdelicDensityStatement`, the topological implication
used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.3, pp. 836–837. The hypotheses supply the local maps, the
equality of levels of VII.6.2 (1), p. 835, and the density at infinity.
The proof uses three auxiliary private lemmas.

**Surjectivity at the finite places** (`finite_surjective`). For a point
$y$ of the target restricted product choose, for each $i$, a preimage
$x_i$ of $y_i$ under $\varphi_i$, taking it in $K_i$ whenever
$y_i\in\varphi_i(K_i)$. For almost all $i$ both $y_i\in L_i$ and
$\varphi_i(K_i)=L_i$, so $x_i\in K_i$. Thus $x$ is a point of the source
restricted product and $\varphi_f(x)=y$.

**Continuity at the finite places** follows from
`RestrictedProduct.mapAlong_continuous`.

**Openness at the finite places** (`finite_open`). Around a source point
$x$ take $U_i=K_i$ if $K_i$ is open and contains $x_i$, and $U_i=G_i$
otherwise, and put $V_i=\varphi_i(U_i)$. Both families are open, contain
$x_i$ and $\varphi_i(x_i)$, and agree with $K_i$ and $L_i$ for almost all
$i$. The homeomorphism `RestrictedProduct.coordinateBoxHomeomorph`
identifies the restricted product subsets cut out by $(U_i)$ and $(V_i)$
with the ordinary products $\prod_i U_i$ and $\prod_i V_i$, and
`RestrictedProduct.isOpen_coordinateBox` shows that the second subset is open
in the target. The restricted maps $U_i\to V_i$ are open and surjective, so
`IsOpenMap.piMap` makes the product map open. Hence, for an open set $W$
containing $x$, the image of $W\cap\prod_i U_i$ is an open neighbourhood of
$\varphi_f(x)$ contained in $\varphi_f(W)$, and $\varphi_f(W)$ is open.

**Surjectivity modulo the global subgroup** (`quotient_surjective`). Take
a representative $y=(y_\infty,y_f)$ of a class in
$(H_\infty\times H_f)/\Delta$. The set of $t\in H_\infty$ with
$y_\infty t\in a(G_\infty)$ is open, because $a$ is an open map, and it
contains $y_\infty^{-1}$. By density it contains the archimedean component
of some $d\in\Delta$. Then $y_\infty d_\infty$ lies in the image of $a$,
and $y_f d_f$ lies in the image of $\varphi_f$ by surjectivity at the
finite places. So $yd$ lifts to $G_\infty\times G_f$, and it represents
the same class as $y$. Surjectivity of $a$ is not used.

**Assembly** (`adelicDensity`). Since $K_i$ is open and
$\varphi_i(K_i)=L_i$ for almost all $i$, and $\varphi_i$ is open, $L_i$ is
open for almost all $i$. By
`RestrictedProduct.isTopologicalGroup_of_eventually_open` the finite target
is then a topological group, so the quotient by $\Delta$ is formed in a
topological group and its projection is continuous and open. The product
$a\times\varphi_f$ is continuous and open, and composing it with the
projection gives the second open quotient map.
