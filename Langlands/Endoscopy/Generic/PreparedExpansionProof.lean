import Langlands.Endoscopy.Generic.PreparedExpansion
import Langlands.Endoscopy.Tempered.LocalHoweProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Haar invariance and the local Howe criterion -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory ValuativeRel
universe g i v o k r

/-- Invariance of the pairing first implies additivity and then forces the
square of the determinant to be one. -/
theorem measurePreserving_of_pairing {F Y : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y} (hn : β.Nondegenerate)
    (ν : Measure Y) [ν.IsAddHaarMeasure] {G : Type g} [Group G] [TopologicalSpace G]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y] (g : G)
    (h : ∀ x y, β (g • x) (g • y) = β x y) : MeasurePreserving (Homeomorph.smul g) ν ν := by
  classical
  let E : Y ≃ₗ[F] Y :=
    { (Homeomorph.smul g).toEquiv with
      map_add' := by
        intro x y
        change g • (x+y) = g • x + g • y
        apply sub_eq_zero.mp
        apply hn.1
        intro z
        obtain ⟨w,rfl⟩ := (Homeomorph.smul g).surjective z
        change β _ (g • w) = 0
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, h, sub_self]
      map_smul' := fun t x => smul_comm g t x }
  let b := Module.finBasis F Y
  have hi : β.comp E.toLinearMap E.toLinearMap = β := by
    ext x y
    exact h x y
  have hd := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_comp b b β E.toLinearMap E.toLinearMap)
  rw [hi, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hsq : (LinearEquiv.det E : F) ^ 2 = 1 := by
    apply mul_right_cancel₀ ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn)
    rw [one_mul, LinearEquiv.coe_det, pow_two, mul_right_comm]
    exact hd.symm
  have hv : valuation F (LinearEquiv.det E : F) = 1 := by
    rcases sq_eq_one_iff.mp hsq with he | he <;> simp [he]
  refine ⟨(Homeomorph.smul g).continuous.measurable,?_⟩
  change ν.map E = ν
  rw [map_linearEquiv_addHaar,distribHaarChar_eq_one_of_valuation_eq_one hv,inv_one,one_smul]

theorem preparedExpansion : PreparedExpansionStatement.{g,i,v,o,k,r} := by
  intro F _ _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ _ μ _ _ _ _ _
    I π O _ D x b χ e h0 h1 N t T hp he ht heq hβ hb
  obtain ⟨hf,hmodel⟩ := hp
  obtain ⟨_,_,hcone,hr,hl⟩ := hf
  have hmp (g : G) := measurePreserving_of_pairing hn dY.measure g (hβ g)
  rw [he] at hcone
  obtain ⟨c,c',hc⟩ := localHowe ψ hs hn dY μ π D e N t ht h0 heq hβ hmp hcone hr hl hb
  exact ⟨c,c',hc,hr,hl,hmodel ψ hs hn dY π e h0 h1 c c' hc⟩

end Langlands.Endoscopy.Generic
