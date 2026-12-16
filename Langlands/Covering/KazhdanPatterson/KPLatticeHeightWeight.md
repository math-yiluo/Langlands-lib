# The volume weight of the projected lattice heights

Let $F$ be a nonarchimedean local field, $L=\mathcal O_F^d$ the integral lattice and $B$ a decomposition of the $d$ coordinates into blocks. For $g\in\mathrm{GL}_d(F)$, `latticeHeight` assigns to each set $S$ of blocks the log volume of the projection of $gL$ to those blocks relative to the projection of $L$. Both volumes use the same integral factor on the complementary coordinates, as in `KPProjectedVolume`.

For each ordering, take the vector of successive differences of the heights of the final segments. Omit coordinate $o$ and take the volume of the convex hull of the resulting vectors in the remaining coordinates. This specifies `latticeWeight`, viewed as complex valued. The normalization uses product Lebesgue measure in those coordinates.

`isLeviWeight_latticeWeight` establishes the following properties.

* Right multiplication by an integral invertible matrix fixes the column lattice, using integrality of both the matrix and its inverse.
* If $g$ preserves a nontrivial partition of the blocks, the column action commutes with taking the coordinates in one part from one vector and the remaining coordinates from another. Thus $gL$ splits along the partition. The relative volume identity gives additivity of the heights across this cut. Choose the part omitting $o$. Its fixed coordinate sum forces the projected convex hull into a proper affine hyperplane.
* Left multiplication by a Levi element $l$ adds the height of $lL$ relative to $L$. Indeed one can use the split intermediate lattice $lL$, then cancel the common action of $l$. Since $lL$ splits along every block cut, the extra height is the sum of the individual block heights. This translates the polytope and preserves volume.

The second property gives a geometric version of Mezo, *Matching of weighted orbital integrals for metaplectic correspondences*, Lemma 2, p. 486. `tame_lattice_weighted_unit` applies `tame_weighted_unit` with this explicit weight. In characteristic zero and rank greater than one, assume Mezo's Assumption 1, tame degree with a primitive root, a splitting over the integral subgroup, primary Levi blocks and regular semisimple power. Then the normalized linear weighted unit integrals over the relative block translates sum to the normalized covered weighted unit integral. They all converge absolutely for the same quotient measure finite on compact sets. The omitted volume coordinate and the coordinate fixing the relative translates are independent choices.
