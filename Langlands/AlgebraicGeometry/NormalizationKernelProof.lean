import Langlands.AlgebraicGeometry.NormalizationKernel.Comparison

/-! # The affine group of lines framed on the normalization -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry
open NormalizationKernel

/-- The affine group of framed lines has dimension equal to Serre's normalization defect. -/
theorem normalizationKernel : NormalizationKernelStatement.{u} := by
  intro k _ _ Y Z y hy _ hd ξ hξ
  obtain ⟨hq, C, D, _, _, _, _, ⟨G⟩⟩ := exists_geometry y ξ hy hd hξ
  refine ⟨hq, ?_⟩
  have := hξ.1
  have := finite_residue G.f G.g G.exact G.onto
  obtain ⟨σ⟩ := exists_slice G.embedding Subtype.val_injective
  have := σ.affine
  have := isAffine_of_isAffineHom σ.group.X.hom
  obtain ⟨E, he⟩ := (G.comparison σ).represents σ.affine σ.finiteType
  refine ⟨E, ?_⟩
  have hdim : σ.dimension = serreDelta y ξ :=
    Nat.add_right_cancel (σ.dimension_add.trans (residue_dimension G.f G.g G.exact G.onto).symm)
  rw [he, σ.dim, hdim]

end Langlands.AlgebraicGeometry
