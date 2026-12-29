# Compact cokernels and surjectivity on the first derived limit

This proves the surjectivity direction of the comparison in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.5, Lemma 3.5.3, in the cocycle formulation `LimOneSurjectivityStatement`.

For each index $i$, let $E_i$ be the fixed field of its open normal subgroup. By Galois correspondence the subgroup fixing $E_i$ is exactly the given subgroup. Thus `exists_coker_topology` applies with this field and gives a compact Hausdorff group topology on the cokernel $D_i$ of the principal map in degree one. In this topology the projection $q_i$ from the compact group of norm-one idèle-class representatives is continuous and surjective.

Given $i\le j$, use $E_i\subseteq E_j$ to form the descent map $r_{ji}$ on the representative groups. By `normC_downNorm` it satisfies
$$
 d_{ji}\circ q_j=q_i\circ r_{ji},
$$
where $d_{ji}$ is the transition on cokernels. The right side is continuous by `continuous_downNorm`. The map $q_j$ is a quotient map since its domain is compact and its codomain Hausdorff. Hence $d_{ji}$ is continuous. This proves `LevelFirst.cokernelCompactness` for the whole system with a single choice of topology at each index.

Finally apply `LevelFirst.surjectivity_of_compactness`. Along the given tower, compactness solves the successor equations for the images of a sequence $L_n$ of adelic degree-one cocycles in $D_n$. Lift the solutions to cocycles. The discrepancies lie in the product of global images and total coboundaries. Surjectivity of the transitions on adelic zero-cochains absorbs the coboundaries into the lifts. The resulting global cocycles $z_n$ and adelic cocycles $E_n$ satisfy
$$
 L_n = \operatorname{embed}(z_n) E_n / d_{n+1,n}(E_{n+1})
$$
in both cochain components, with the global contribution equal to one in the second component.
