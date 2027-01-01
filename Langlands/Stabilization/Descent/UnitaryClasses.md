# The stable orbit of the unitary identity in descent coordinates

`PrenormParameters.UnitaryClassesStatement` specializes the parameter and
orbit comparisons to `UnitaryOrbit.Chart` and a diagonal frame `E`. It uses
`Diagonal.realizes x p` from `UnitaryAction` for the explicit geometric
calculation. In particular the input specifies a positive readout for the
rational identity, the product coordinates of its torus point and a family
of normalizer lifts. The statement applies to any such realization. The
existence assertion for the prescribed change of basis is the separate
`UnitaryActionStatement`.

Let $K$ compare the parameter spaces, $J$ the stable classes and $H$ the
positive chambers. Write $a$ for the point obtained from `unitaryPoint C`
by `J.point` and $q$ for the descent pair `K.pair p.val`. The statement
requires that $a$ has value $1$, the ordinary-prenorm square commutes at
this class, and $q$ is in the normalized fibre of `J.chiDesc (orbitClass a)`.
The torus point in the two products of `UnitaryFrame` is $(-1,1)$. On the
whole torus the Weyl part of the cocycle swaps the two products on the outer
coset and fixes them otherwise. The specified matrix lifts still carry the
Weyl element of the descent pair, are based at the translated point and
differ from the translated cochain by a connected-centralizer element.

For any rational semisimple point $b$ of this twisted space, its stable
orbit has label `q.classOf` exactly when its value is stably conjugate to
$1$. This identifies the fibre of the stable-class injection, leaving the
rational conjugacy classes inside the orbit undetermined.

The general formulas are Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.1.1 (1)–(4), pp. 749–750, and VII.1.2, pp. 751–756.
The explicit coordinates are internal to `UnitaryChart`, `UnitaryFrame` and
`UnitaryAction`. Only an ordinary prenorm is needed.
