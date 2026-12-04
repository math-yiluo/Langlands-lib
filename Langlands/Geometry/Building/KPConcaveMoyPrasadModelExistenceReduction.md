# Finite concave model existence from the residue step of the ordered cell

`CellFactorizationStepStatement` asserts the residue step `CellFactorizationStep` for all
building data over the maximal unramified extension of every nonarchimedean local field.

`depthMoyPrasadCellFactorization_of_step` derives `DepthMoyPrasadCellFactorizationStatement`
from it, by the induction over integer truncations in `cellFactorizationAt_of_step`.

`unramifiedConcaveModelExistence_of_cellFactorizationStep` derives
`UnramifiedConcaveModelExistenceStatement` from it. Ordinary replacement of the strict depths
(`exists_ordinary_depthMoyPrasad_eq`) and apartment translation to nonnegative ordinary depths
(`exists_nonnegative_ordinary_depthMoyPrasad_eq`) preserve the subgroup `depthMoyPrasad`.
The nonnegative ordinary construction `exists_smoothModel_of_nonnegative_concave` supplies the
smooth model with the prescribed integral points, and the two subgroup equalities transport
the identification to the original depth function.
