# Surjectivity on the connected centres

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.10, p. 742, (27), a diagonal map from the connected inverse
image of the global centre in the simply connected group is multiplied by
the inclusions of the connected local fixed Levi centres. The resulting
map onto the product of the connected local fixed centres of the $R_v$ is
surjective by surjectivity of $\widehat D$. Page 744, after (29), uses the
same argument on the centres without the simply connected cover.

`ComponentLiftStatement` isolates the group argument common to both uses.
In `ComponentDiagram V`, write $X,U,Z$ for the source of the relative
centre map, its first target, and the group providing diagonal lifts,
respectively. All groups are commutative. At each $v$ in the finite set of
places $V$, take subgroups $H_v^0,L_v,L_v^0$ of $H_v$, with
$L_v^0\le H_v^0\cap L_v$. Here $H_v$ models the local fixed centre of
$R_v$, $L_v$ that of $L_v$, and the superscript $0$ marks their identity
components. The abstract subgroups need only satisfy the stated inclusions.

Write $a$ and $b$ for `first` and `second`. Suppose
$$
 (a,b)\colon X\longrightarrow U\times\prod_v H_v/L_v
$$
is onto. The map `cover` from $Z$ to $X$ has image in $\ker a$, and the
localization `loc` maps $Z$ to $\prod_v H_v^0$. Its reduction modulo the
$L_v$ agrees with $b\circ\mathrm{cover}$. Assume that the image of
`cover` has finite index in $\ker a$ and each $L_v^0$ has finite index in
$L_v$ (the relative indices in Lean are nonzero). Assume also that each
$H_v^0$ admits roots of every positive integral order, as for the complex
points of a torus. Then `ComponentDiagram.assemble`, given by
$$
 Z\times\prod_v L_v^0\longrightarrow\prod_v H_v^0,\qquad
 (z,t)\longmapsto (\mathrm{loc}(z)_v t_v)_v,
$$
is onto. In the expression for $y_v$ below (27) one uses
$t_v=(\tau'_{v,\mathrm{sc}})^{-1}$.

This formulation takes the group maps, component indices and root
properties as input. It does not construct the centres of a reductive
group or prove the geometric hypotheses for them.
