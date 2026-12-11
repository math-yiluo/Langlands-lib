import Langlands.Representation.Archimedean.StarPolarUnitaryMultiplicity
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Admissibility and multiplicities of irreducible unitary representations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Irreducible unitary representations are admissible and their compact-type multiplicities
are bounded by the dimension of the type. -/
theorem irreducibleUnitaryMultiplicity : IrreducibleUnitaryMultiplicityStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π hu hirr
  refine ⟨R.isAdmissible_of_isIrreducible_isUnitary π hirr hu, 1, ?_⟩
  intro d τ hτc hτi
  have h := Archimedean.finrank_intertwiners_le_of_isStarPolar
    R.complexMatrixRealization R.isEmbedding_complexMatrixRealization
    R.isStarPolar_complexMatrixRealization R.maximalCompact
    R.unitaryPreimage_complexMatrixRealization.symm π.action π.continuous_action hu hirr d τ hτc hτi
  refine ⟨h.1, ?_⟩
  rw [one_mul]
  exact_mod_cast h.2

end Langlands.RealReductive
