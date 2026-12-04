import Langlands.Shimura.LevelComponents
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Shimura.Unitary.HarrisArithmeticSubgroup

/-! # Hausdorffness of the actual Harris level spaces -/

noncomputable section

set_option autoImplicit false

open NumberField _root_.Algebra
open scoped Classical

namespace Langlands.Shimura.HarrisSignatureCharts

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]
  (K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)

local notation "ι" => AlgebraInvolution.finiteAdelicDiagonal D.rationalInvolution
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "K∞" => harrisKInfinity n (E →+* ℝ) C.distinguished

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem componentOrbitRel_eq (g : D.rationalInvolution.FiniteAdelicPoints) :
    MulAction.orbitRel (LevelSpace.componentStabilizer ι K.subgroup g) C.Domain =
      MulAction.orbitRel (C.realArithmeticSubgroup D K g) (Gℝ ⧸ K∞) := by
  ext x y
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨C.rationalMap γ, γ.val, γ.property, rfl⟩, hγ⟩
  · rintro ⟨δ, hδ⟩
    obtain ⟨γ, hγ, he⟩ := δ.property
    exact ⟨⟨γ, hγ⟩, by
      change @SMul.smul Gℝ (Gℝ ⧸ K∞) inferInstance (C.rationalMap γ) y = x
      rw [he]
      exact hδ⟩

/-- In the chart at `g`, the rational stabilizer and its real image yield the same quotient. -/
def componentArithmeticHomeomorph (g : D.rationalInvolution.FiniteAdelicPoints) :
    LevelSpace.ComponentSpace (X := C.Domain) ι K.subgroup g ≃ₜ
      Quotient (MulAction.orbitRel (C.realArithmeticSubgroup D K g) (Gℝ ⧸ K∞)) := by
  change Quotient (MulAction.orbitRel (LevelSpace.componentStabilizer ι K.subgroup g) C.Domain) ≃ₜ _
  rw [componentOrbitRel_eq D C K g]
  exact @Homeomorph.refl _ (@instTopologicalSpaceQuotient (Gℝ ⧸ K∞) _ inferInstance)

/-- Every level of the actual Harris tower is Hausdorff. -/
theorem t2Space_tower : T2Space (C.tower.obj K) := by
  let : ContinuousConstSMul D.rationalInvolution.similitudes C.Domain :=
    ⟨fun γ => show Continuous (fun x : Gℝ ⧸ K∞ => C.rationalMap γ • x) from
      continuous_const_smul (C.rationalMap γ)⟩
  change T2Space (LevelSpace (X := C.Domain) ι K.subgroup)
  apply (LevelSpace.t2Space_iff_components ι K.subgroup K.openSubgroup.isOpen).mpr
  intro g
  let := t2Space_harrisArithmeticQuotient n (E →+* ℝ) C.distinguished
    (lt_trans Nat.zero_lt_one D.rank_gt_one) (C.realArithmeticSubgroup D K g)
    (C.realArithmeticSubgroup_closed_discrete D K g).1
    (fun _ h => C.abs_multiplier_of_mem_realArithmeticSubgroup D K g h)
  exact (C.componentArithmeticHomeomorph D K g).isEmbedding.t2Space

end Langlands.Shimura.HarrisSignatureCharts
