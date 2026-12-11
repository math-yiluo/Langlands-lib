# Topological inputs for Borel data realized in products of general linear groups

Let `X : B.MatrixModel n L` be a matrix model of Borel data `B = (M, U, P)` of a topological
group `G` (module `PrincipalSeriesMatrixBruhat`).

* `MatrixModel.continuous_projection`: if the fields `L_s` are topological and `X.toHom` is
  a topological embedding, the Levi projection `P → M` of the Borel is continuous. In the
  model the projection takes the diagonal part of an upper triangular matrix
  (`toHom_projection_val`, `toHom_projection_inv_val`), which is continuous in the matrix
  entries and in the entries of the inverse.
* `MatrixModel.isLimitOfCompactSubgroups`: if every `L_s` is a nonarchimedean local field
  and `X.toHom` is a closed embedding, then `U` is a limit of compact subgroups: every
  compact subset of `U` lies in a compact subgroup. The image of a compact `C ⊆ U` in each
  factor lies in a compact subgroup `K_s` of the upper unipotent group of `GL_n(L_s)`
  (`localField_upperUnipotent_isLimitOfCompactSubgroups`); the preimage of `∏_s K_s` in `U`
  is a subgroup containing `C`, and it is compact because `X.toHom` is a closed embedding.
