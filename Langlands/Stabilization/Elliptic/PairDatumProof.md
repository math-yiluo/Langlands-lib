# Construction of the elliptic Galois datum

`pairDatum` first applies `pairCocycle` to lift the Kottwitz element to a point $u$ whose quotient by its Galois translates defines a locally trivial central cocycle. Then `pairExtension` gives a closed subgroup $E$ of the product of the matrix group and the absolute Galois group.

The inverse image of $E$ in the ambient L-group is closed by continuity of the inclusion. The prescribed lifts on the dual torus give surjectivity onto the Galois group. On an open subgroup every $(1,\sigma)$ belongs to $E$. If $(g,\sigma)$ is any other lift over this subgroup, then $(g,\sigma)(1,\sigma)^{-1}=(g,1)$ belongs to $E$. Hence its conjugation action on the kernel is inner, as required by `ExtensionDatum.outer_open`.

The remaining fields come from the semisimplicity, kernel, conjugation and ellipticity conclusions of `pairExtension` and the cocycle and local splitting conclusions of `pairCocycle`. Keeping the same subgroup preserves both the dual torus inclusion and the action of the chosen lifts.
