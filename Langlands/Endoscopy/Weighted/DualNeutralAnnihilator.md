# Identity components of annihilators in the dual torus

Let $D$ be a based root datum and $S$ any subgroup of its cocharacter
lattice $Y$. In the complex dual torus $\operatorname{Hom}(Y,\mathbf C^\times)$
write $S^\perp$ for the subgroup of points taking value one on $S$.
`DualNeutralAnnihilatorStatement D` asserts
$$
(S^\perp)^0 = (S^{\rm sat})^\perp,\qquad
[S^\perp : (S^\perp)^0] < \infty ,
$$
where $S^{\rm sat}$ consists of the elements of $Y$ with a positive
multiple in $S$. Here `dualNeutral` uses the topology induced on the
subgroup by all evaluations at elements of $Y$.

This is the general lattice fact underlying the connected fixed-centre
character formula of Waldspurger, §6.3 p. 170, in the paragraph beginning
“Pour tout Z-module A” after (20). To see the role of saturation, the
torsion in $Y/S$ is $S^{\rm sat}/S$. Its characters form a finite group.
The characters killing it factor through a free abelian group of finite
rank, whose complex points form a connected torus. The statement isolates
this argument for arbitrary character equations, including the case of
the zero lattice.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
