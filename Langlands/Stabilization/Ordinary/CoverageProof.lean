import Langlands.Stabilization.Ordinary.CoverageTensor

/-! # Coverage by realized ordinary transfer tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

/-- Beyond a finite threshold, restriction of the projection is a realized
tensor and extension by the outside unit recovers the projection. -/
theorem coverage (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G) :
    CoverageStatement F G Z ζ Lv := by
  rintro i A hA hK ⟨L₀, h₀⟩ f
  obtain ⟨g, rfl⟩ := A.D.toNormOne_surjective f
  obtain ⟨S, hS⟩ := eventually_fits h₀ (A.D.toNormOne g)
  refine ⟨S, fun L hL ha ho => ?_⟩
  obtain ⟨t, ht⟩ := Coverage.levelSlice_mem_range i L hA hK g
  refine ⟨t, ?_⟩
  rw [ht]
  exact project_eq_extend_levelSlice L (hS L hL ha ho)

end Langlands.Stabilization.Ordinary.RealizedLevels
