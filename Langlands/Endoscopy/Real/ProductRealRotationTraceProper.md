# Proper conjugation over compact families of twisted rotations

For the full real orthogonal group $O$ of the even space, a set $K\subseteq O$
and a subgroup $H\le O$, `orthogonalConjugation` is the map
$$
  K\times H\longrightarrow O,\qquad (x,g)\longmapsto g^{-1}xg.
$$
`isProperMap_conjugation` proves that this map is proper when $K$ is compact,
$H$ is closed, and each $x\in K$ preserves no nonzero totally isotropic real
subspace. In particular the union of the special orthogonal conjugacy classes
over $K$ is closed. For simple twisted rotations `isProperMap_twisted_rotations`
allows the chart and plane signs to vary on $K$, using
`hasNoInvariantIsotropicSubspace_of_regularChartSet`. The centralizer of each
such rotation in the special orthogonal group is compact by taking the fibre at
the rotation for a singleton family and projecting to the group.

## Derivation by normalization of the conjugator

`isClosedEmbedding_realMatrix` exhibits $O$ as a closed subspace of the real
matrix space. The topology agrees by the open embedding of the unit group of
the matrix algebra. Preserving the pairing is a closed condition on matrices.
Nondegeneracy and finite dimension make every such matrix invertible.

Let $Q\subseteq O$ be compact. Introduce $x\in K$, $y\in Q$ and a pair $(A,t)$
on the unit sphere in the product of matrix space with $\mathbb R$. Impose the
closed conditions
$$
  xA=Ay,\qquad \langle Av,Aw\rangle=t^2\langle v,w\rangle
  \quad\text{for all }v,w,
$$
where the brackets denote the given symmetric form. The resulting set is
compact. At $t=0$ the image of $A$ would be totally isotropic and stabilized by
$x$, since $y$ is surjective. The hypothesis would give $A=0$, contradicting
the sphere condition. Thus $(A,t)\mapsto t^{-1}A$ is continuous on this set.

For $y=g^{-1}xg$ take $(A,t)$ to be the normalization of $(g,1)$. This shows that
all possible $g$ belong to the compact inverse image in $O$ of the resulting
compact matrix set. Intersecting with $H$ gives a compact bound on the second
factor. The inverse image of $Q$ under conjugation is closed inside the product
of $K$ with this bound. The compact preimage criterion applies since $O$ is
locally compact Hausdorff.
