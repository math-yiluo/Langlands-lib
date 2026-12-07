# Free cokernels of scalar presentations with a Schur complement decomposition

Module `Langlands.Cohomology.ArtinComparison.SchurPresentationFree`, namespace
`Langlands.Cohomology.ArtinComparison`. It connects the matrix algebra of `MatrixRankSplitting`
with cokernel presentations of sheaves of modules. The content is internal to the Library.

- `nonempty_free_iso_of_eq_mul_inv_mul`: let `M` be the cokernel of the morphism of free modules
  whose entries are multiplications by `ψ (Φ i k)`, where `Φ` is a matrix over a commutative ring
  and `ψ` a ring homomorphism to the sections over a terminal object. Suppose `Φ` has an
  invertible minor `B = Φ_{ρκ}` with `ρ = e ∘ Sum.inl`, and `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`. Then `M`
  is free of rank `d`. The proof takes the matrices of `exists_splitting_of_eq_mul_inv_mul` to
  morphisms with `freeMat` and applies `isColimitCokernelCoforkOfSplitting`. This exhibits
  `free (Fin d)` as a second cokernel, which is isomorphic to `M`.
- `exists_scalarEnd_matrix_of_isColimit`: a cokernel presentation by a morphism of finite free
  modules can be rewritten with a matrix of multiplications by sections over a terminal object
  (`scalarEnd_app_one`).
- `exists_scalarEnd_presentation_of_presentation` and `exists_scalarEnd_presentation`: on a
  topological space, a sheaf of modules of finite presentation is, near each point, the
  cokernel of such a matrix over an open neighbourhood `U`. It comes from a presentation of the
  restriction to `U` in Mathlib's sense (`Presentation.isColimit`).
- `exists_isColimit_overMap_scalarEnd`: restricting a presentation with such a matrix along
  `f : X ⟶ Y` gives a presentation whose matrix consists of multiplications by the restricted
  sections. This combines `exists_isColimit_freeMat_map` with `transportEnd_overMap_scalarEnd`.
