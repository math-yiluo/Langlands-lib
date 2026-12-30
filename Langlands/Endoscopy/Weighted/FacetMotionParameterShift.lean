import Langlands.Endoscopy.Weighted.FacetMotionGalois
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms

/-! # The translation between the source and target torus shifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)
    {v w : ToralPoint D ℚ} {t : Transport R k}
    {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    {hv : TamePoint (ringChar k) v} {hw : TamePoint (ringChar k) w}

local notation "K" => SeparableClosure F

namespace Chart.OriginModel

/-- For an invariant displacement the ratio of the two full shifts is fixed
over the tame field. -/
theorem ratio_tame (ht : C.Realizes t) (ha : C.FullShift hv a) (hb : C.FullShift hw b)
    (hd : t.FixedDirection (w - v)) (σ : Gal(K/F)) (hσ : σ ∈ B.tameField.fixingSubgroup) :
    σ • (C.point a * (C.point b)⁻¹) = C.point a * (C.point b)⁻¹ := by
  have hvb (χ : D.X) {d : ℚ} (h : ¬ ringChar k ∣ d.den) (he : d = (w - v) χ) :
      (Lie.characterValue (C.L.weight χ) (b * a⁻¹) : K) = B.power d h := by
    unfold Lie.characterValue
    rw [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
    change (Lie.characterValue (C.L.weight χ) b : K) /
      (Lie.characterValue (C.L.weight χ) a : K) = _
    rw [ha χ, hb χ, div_eq_iff (B.power_ne_zero _ _), ← B.power_add h (hv χ)]
    congr 1
    rw [he, LinearMap.sub_apply, sub_add_cancel]
  apply inv_injective
  rw [← smul_inv', mul_inv_rev, inv_inv]
  have he : C.point (b * a⁻¹) = C.point b * (C.point a)⁻¹ := by
    rw [Chart.point_eq, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv,
      Chart.point_eq, Chart.point_eq]
  rw [← he]
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨c, ec, hc⟩ := ht.torus τ σ hτ (b * a⁻¹)
  rw [ec]
  apply congrArg C.point
  apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
  intro χ
  obtain ⟨ξ, rfl⟩ := C.L.weight.surjective χ
  obtain ⟨ψ, rfl⟩ := (t.weight τ).surjective ξ
  have hψ : ¬ ringChar k ∣ ((w - v) ψ).den := by
    rw [LinearMap.sub_apply, sub_eq_add_neg]
    exact not_dvd_den_add (hw ψ) (by simpa using hv ψ)
  apply Units.ext
  rw [← hc, hvb ψ hψ rfl, hvb (t.weight τ ψ) hψ (hd τ ψ).symm]
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _ (B.power_mem _ _)

/-- Conjugating the Galois coboundary of the ratio by the source shift
gives the integral correction between the two positions. -/
theorem ratio_integral (ht : C.Realizes t) (ha : C.FullShift hv a) (hb : C.FullShift hw b)
    (hd : t.FixedDirection (w - v)) (σ : Gal(K/F)) :
    sectionsEquiv C.G (C.point a * ((C.point a * (C.point b)⁻¹)⁻¹ *
      (σ • (C.point a * (C.point b)⁻¹))) * (C.point a)⁻¹) ∈ M.model.integralPoints := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨s, _, hs, _, _⟩ := M.exists_correction_ratio ht hτ ha hb hd
  have hc : Commute (C.point a) (C.point b) := by
    unfold Commute SemiconjBy
    rw [Chart.point_eq, Chart.point_eq, ← map_mul, ← map_mul, ← MonObj.mul_comp,
      ← MonObj.mul_comp, mul_comm a b]
  refine ⟨s, (MulEquiv.symm_apply_eq _).mp ?_⟩
  rw [hs, Chart.originCorrection, Chart.originCorrection]
  rw [hc.inv_right.eq, mul_inv_rev, inv_inv, smul_mul', smul_inv']
  group

end Chart.OriginModel

end Langlands.Endoscopy.Weighted.Facet
