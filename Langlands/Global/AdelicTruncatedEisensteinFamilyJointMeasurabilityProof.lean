import Langlands.Global.AdelicTruncatedEisensteinFamilyJointMeasurabilityStatement
import Langlands.Global.AdelicStandardEisensteinTruncationMeasurability

/-! # Joint measurability of truncated holomorphic Eisenstein families -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme ArthurTruncation

/-- Scalar meromorphic continuation suffices for joint measurability on the norm-one quotient. -/
theorem localTruncatedEisensteinFamilyJointMeasurability :
    LocalTruncatedEisensteinFamilyJointMeasurabilityStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν K _ _ D hρ hK₀ hK N d rho hsmooth hcalc _
    μ₁ hμ₁ J q v b E DE hv _ hE hreg n e C hC hCE
  have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
  refine ⟨0, fun Tp _ => ?_⟩
  exact aestronglyMeasurable_normOneTruncation_standardEisensteinFamily hG hi hν D hJ hK₀ (hK J) hρ
    Tp e C μ₁ v b E DE hC hμ₁ (fun l => ⟨(hv l).1.1, (hv l).1.2.1.1⟩) hE hreg hCE

end Langlands.Global
