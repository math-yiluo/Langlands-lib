# Fixed centres from integral relations

This calculation supplies the centre conditions in the splitting of
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), using the projected lattice
formalism of `PairedSplitting`.

For a set of roots $U$, `original_center_eq` identifies the fixed
centre with the annihilator of `centerRelations`. A character is fixed
by the group action precisely when it kills all the differences
$y-\sigma(g)y$ for the action on cocharacters. The remaining equations
say it kills the coroots from $U$. Both sets of equations pass to their
integral spans.

Write $R_H$ for the integral relations at $H$ and $q$ for a projection
whose kernel on each $R_H$ is $R_\bot$. If $q(R_A)$ and $q(R_B)$ are
disjoint, an element of $R_A\cap R_B$ maps to zero, so it belongs to
$R_\bot$. Monotonicity gives the opposite inclusion. Passing to
annihilators gives `CenterPresentation.center_product`, including the
finite components. `CenterPresentation.ofRoots` builds this presentation
from a monotone family of root sets with the stated kernel property.

For each nonzero determinant, `RootInduction.Cuts.centers_of_lattices`
assumes disjointness of the projected lattices and finite index of their
sum in the lattice of the ambient row. The preceding product calculation
and `CenterPresentation.center_index` give both original centre conditions.
With adapted bases on the admitted induced systems, `centers_of_adapted`
then supplies all the centre hypotheses of the splitting argument.
