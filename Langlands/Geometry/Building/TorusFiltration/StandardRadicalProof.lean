import Langlands.Geometry.Building.TorusFiltration.StandardRadicalStatement
import Langlands.Geometry.Building.TorusFiltration.ZeroPlusRadicalComparison

/-! # Proof of the standard zero-plus radical description -/

noncomputable section

universe u

namespace Langlands.Geometry.Building

/-- KP Proposition B.9.1 over the maximal unramified field: the integral
sections of the connected Néron model whose reductions lie in the unipotent
radical of the special fibre map onto `T(K)^0 ∩ T(K)^std_{0+}`. -/
theorem standardTorusZeroPlusRadical : StandardTorusZeroPlusRadicalStatement.{u} := by
  intro F _ _ _ _ T _ hT
  obtain ⟨U, i, hi, h, -⟩ := exists_standardZeroPlus_radicalPreimage F T hT
  exact ⟨U, i, hi, h.symm⟩

end Langlands.Geometry.Building
