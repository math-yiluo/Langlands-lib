# Bounding the number of endoscopic stable classes

`StableCorrespondence.endoscopicClassesFinite` proves
`EndoscopicClassesStatement`, the finiteness in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.1, p. 693.
The argument combines geometric finiteness with the local splitting of
geometric conjugacy classes. It bounds the classes even if one drops the
condition on descent of the transported graph from the correspondence.

## Passage to a completion

Suppose a positive power of the twisting automorphism is inner over
$\bar F$. For an extension $L/F$, choose an embedding
$\bar F\hookrightarrow\bar L$ over $F$. Pulling back the given inner
map along this embedding gives an inner map over $\bar L$. Naturality
of the isomorphism comparing successive pullbacks with the pullback by
the composite identifies this with the same power of the twist obtained
by way of $L$. Here innerness is invariant under an intertwining
isomorphism because it sends the point inducing an inner automorphism
to a point inducing the transported automorphism. This proves
`outer_order_extend` and supplies the power needed at each completion.

## A local fibre

Choose a representative $p_0$ of the source stable class. Every
representative $p$ used in a diagram is stably conjugate to $p_0$, so
there is a geometric transporter from $p$ to $p_0$. The multiplicative
comparison of points of the base change with points over the algebraic
closure respects both extension of rational points and the twisting
automorphism. Thus it identifies the transporter equation of stable
conjugacy with twisted conjugation in the chart (`conj_endpoint`).
Composing with the source transporter in the diagram gives a conjugacy
from $t e$ to $p_0$. Consequently $u=\xi(t)$ belongs to the finite set
of `normParametersFinite` for $p_0$.

Fix such a parameter. Every target class under consideration contains
a rational point geometrically conjugate to $y=T'(u)e'$, where $T'$
denotes the target torus embedding. If no such class exists there is
nothing to count. Otherwise choose one such point $q_0$ and a transporter
$x_0$ from $y$ to $q_0$. For any other such point $q$ with transporter
$x$, the product $x_0^{-1}x$ takes $q_0$ to $q$. The rational stable
classes in the geometric orbit of $q_0$ form a finite set by
`stableSplitting`. Restricting each class to the semisimple points gives
a finite family of sets. Each target class lies in this family because
stable conjugacy is an equivalence relation. A class is determined by
its underlying set, proving `finite_overPoint`.

Taking the union over the finite set of parameters bounds the local
fibre. At infinite places one uses the finite absolute Galois group of
the completion. At finite places one uses the nonarchimedean local field
case of `stableSplitting`. The set over $F_V$ is the finite product of
these fibres, including the empty product when $V$ is empty.
