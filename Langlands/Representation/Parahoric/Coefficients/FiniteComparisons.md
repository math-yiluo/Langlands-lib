# Inflation and change on finite-dimensional modules

Work in `Langlands.Parahoric.Coefficients` over a field $k$. `FD k G` is
the full subcategory of finite-dimensional smooth representations. For a
continuous homomorphism $q$, `fdPull` restricts pullback to this subcategory
because it preserves the vector space. It acts by the original map on
morphisms.

A genuine product means `Pair.IsProduct`, including closedness of both
outside subgroups and bijectivity of multiplication. For `F : D.Hom E`, the inflation and restriction comparison `fdResInfl`
requires the two ambient groups to be profinite with invertible pro-order
in $k$. The induction comparison `fdIndInfl` uses surjectivity of `F.q`,
genuine products for both pairs, and profinite middle groups of invertible
pro-order. These conditions give the induction functors on the two
finite-dimensional categories. For a common middle map and two genuine products
satisfying the four intersection factorizations of `Pair.Compatible`,
`fdChangeRes` and `fdChangeInd` implement change of decomposition. The
ambient group is profinite of invertible pro-order and for induction the
same assumptions are made on the middle group.

In each case `ObjectProperty.isoMk` lifts the isomorphism on smooth
modules. Faithfulness of the inclusion reduces naturality to that of the
original isomorphism. Each `_hom` formula identifies the underlying
component, so `resInfl_project`, `indInfl_onto_deflFun`,
`changeRes_project` and `changeInd_onto` continue to describe the maps
from the original spaces, with the same ordered averages. The full function
space used to present induction need not itself be finite-dimensional.

For an Iwahori decomposition `I`, compactness of the Levi follows from
closedness and its pro-order condition follows by passing to a subgroup.
The same conditions descend to every compatible finite level `P`.
`fdResLevel` and `fdIndLevel` are the corresponding inflation squares.
If the kernel acts trivially, `fdDescendG` and `fdDescendL` give objects
downstairs and `fdResOfLevel`, `fdIndOfLevel` compute the parahoric images
by inflation. `exists_fdResOfLevel` and `exists_fdIndOfLevel` give such a
basis level for every finite-dimensional input. They use the common open
stabilizer of a finite spanning set and then the decomposition basis.

The finite-level method follows Crisp–Meir–Onn, *A variant of Harish-Chandra
functors*, `crisp-meir-onn-1607-04486-v1`, Theorem 2.15(4)–(6), p. 10 and
proof pp. 11–12, for complex representations and virtual decompositions.
Compare Dat, *Finitude pour les représentations lisses des groupes
p-adiques*, `dat-math-0607405-v1`, proof of Corollaire 2.6 and Lemme 2.8,
p. 7, and Corollaire 2.9, p. 8, in the pro-$p$ setting of Proposition 2.2.
Here the comparisons are obtained from the smooth results for genuine
products over fields of invertible pro-order. No splitting assumption is
used.
