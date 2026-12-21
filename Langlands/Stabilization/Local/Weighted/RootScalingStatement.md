# Scaling and integral selection preserve root systems

`RootScalingLaws` states consequences of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.8,
printed pp. 204–206, (1)–(3) and (5), in the Euclidean model of
`GMFamily.IsRootSet`. The roots need only span their own subspace.

For `AdmissibleB R B` the map $j(\alpha)=\alpha/B(\alpha)$ is injective
on $R$. Its image is a root system with coroot $B(\alpha)\check\alpha$
at $j(\alpha)$. On each component, scaling is a homothety on either the
roots or their coroots, which accounts for the two cases in (1)–(2).
For $S\subseteq R$, $S$ is a root system if and only if $j(S)$ is.
The Levi flat at each point is unchanged and its positive set is carried
to the positive set by $j$.

For a $\mathbb Z$-submodule $D$, the original roots whose images under
$j$ belong to $D$ form a root system. In fact reflection commutes with
$j$ and the scaled Cartan integer is the original one or the one with
the roots interchanged. Hence the reflected scaled root lies in $D$.
The roots selected by $j(\alpha)|_a\in\mathbb Z\beta$ satisfy the same
conclusion by taking the inverse image of $\mathbb Z\beta$ under
projection. They include all original roots vanishing on $a$.
In both cases $B$ remains admissible since nonorthogonality chains in
a subsystem are also chains in the original system.
