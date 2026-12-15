import Langlands.Covering.KazhdanPatterson.KPArchRadialTransfer
import Langlands.Group.GL.TriangularParabolic
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.Archimedean.GeneralLinear

/-! # Diagonal and shear coordinates for the archimedean triangular group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator ENNReal NNReal

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.Archimedean _root_.MeasureTheory _root_.MeasureTheory.Measure
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "B" => upperTriangularSubgroup 2 𝕜
local notation "K" => unitaryCompact 𝕜 2

private theorem mem_triangular (g : G) : g ∈ B ↔ g.val 1 0 = 0 := by
  rw [mem_upperTriangularSubgroup_iff]
  refine ⟨fun h => h 1 0 (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

private theorem entry_cancel (g : B) : g.val.val 0 0 * g.val.inv 0 0 = 1 := by
  have h : g.val.inv 1 0 = 0 := (mem_triangular _).mp ((B).inv_mem g.property)
  simpa only [mul_zero, add_zero, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two, h] using
    congrArg (fun m => m 0 0) g.val.val_inv

private def upperCoord (g : G) : 𝕜 := g.inv 0 0 * g.val 0 1

private theorem continuous_upperCoord : Continuous (upperCoord (𝕜 := 𝕜)) := by
  unfold upperCoord
  fun_prop

variable {H : Subgroup (Matrix (Fin 2) (Fin 2) 𝕜)ˣ}
  (hH : ∀ g : (Matrix (Fin 2) (Fin 2) 𝕜)ˣ, g ∈ H ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0)

include hH in
private theorem mem_diagPart (g : B) : g.val * shear (-upperCoord g.val) ∈ H := by
  rw [hH]
  simp [-Matrix.coe_units_inv, -Units.inv_eq_val_inv, upperCoord, Matrix.mul_apply, Fin.sum_univ_two,
    shear_val, Matrix.transvection,
    (mem_triangular _).mp g.property, ← mul_assoc, entry_cancel g]

include hH in
private theorem upperCoord_mul (t : H) (z : 𝕜) : upperCoord (t.val * shear z) = z := by
  obtain ⟨ha,hb⟩ := (hH _).mp t.property
  have ht : (t.val⁻¹).val 1 0 = 0 := ((hH _).mp (H.inv_mem t.property)).2
  have he : (t.val⁻¹).val 0 0 * t.val.val 0 0 = 1 :=
    (mul_comm _ _).trans (entry_cancel ⟨t.val, (mem_triangular _).mpr hb⟩)
  have hs : (shear z)⁻¹ = shear (-z) := inv_eq_of_mul_eq_one_right (by rw [← shear_add]; simp)
  unfold upperCoord
  change ((t.val * shear z)⁻¹).val 0 0 * _ = z
  rw [mul_inv_rev, hs]
  simp [-Matrix.coe_units_inv, Matrix.mul_apply, Fin.sum_univ_two, shear_val,
    Matrix.transvection, ha, ht, ← mul_assoc, he]

/-- The diagonal and the shear, in that order, parametrize the upper triangular group. -/
def splitChart (hH : ∀ g : G, g ∈ H ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0) : H × 𝕜 ≃ₜ B where
  toFun p := ⟨p.1.val * shear p.2, (B).mul_mem ((mem_triangular _).mpr ((hH _).mp p.1.property).2)
    ((mem_triangular _).mpr (by simp [shear_val, Matrix.transvection]))⟩
  invFun g := (⟨_, mem_diagPart hH g⟩, upperCoord g.val)
  left_inv := by
    rintro ⟨t,z⟩
    apply Prod.ext
    · apply Subtype.ext
      change t.val * shear z * shear (-upperCoord (t.val * shear z)) = t.val
      rw [upperCoord_mul hH, mul_assoc, ← shear_add, add_neg_cancel, shear_zero, mul_one]
    · exact upperCoord_mul hH t z
  right_inv g := by
    apply Subtype.ext
    change g.val * shear (-upperCoord g.val) * shear (upperCoord g.val) = g.val
    rw [mul_assoc, ← shear_add, neg_add_cancel, shear_zero, mul_one]
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_shear.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun g : B => upperCoord g.val) :=
      continuous_upperCoord.comp continuous_subtype_val
    exact ((continuous_subtype_val.mul (continuous_shear.comp hc.neg)).subtype_mk _).prodMk hc

private def shearShift (z : 𝕜) (t : H) : 𝕜 := t.val.inv 0 0 * (z * t.val.val 1 1)

include hH in
private theorem shear_shift_diag (z : 𝕜) (t : H) :
    shear z * t.val = t.val * shear (shearShift z t) := by
  obtain ⟨ha,hb⟩ := (hH _).mp t.property
  have he : t.val.val 0 0 * t.val.inv 0 0 = 1 := entry_cancel ⟨_, (mem_triangular _).mpr hb⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Matrix.coe_units_inv, -Units.inv_eq_val_inv, shearShift, Matrix.mul_apply,
      Fin.sum_univ_two, shear_val, Matrix.transvection, ha, hb, ← mul_assoc, he]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace H] [BorelSpace H]

private theorem splitChart_haar (τ : Measure H) [τ.IsHaarMeasure] [SigmaFinite τ]
    (η : Measure 𝕜) [η.IsAddHaarMeasure] [MeasurableSpace B] [BorelSpace B] :
    ((τ.prod η).map (splitChart hH)).IsHaarMeasure := by
  let e := splitChart hH
  let σ := (τ.prod η).map e
  have : IsFiniteMeasureOnCompacts σ := IsFiniteMeasureOnCompacts.map _ e
  have : IsOpenPosMeasure σ := e.continuous.isOpenPosMeasure_map e.surjective
  refine { map_mul_left_eq_self := fun p => ?_ }
  let q := e.symm p
  let a := fun x : H × 𝕜 => (q.1 * x.1, shearShift q.2 x.1 + x.2)
  have heq : (p * ·) ∘ e = e ∘ a := by
    funext x
    have h : p = e q := (e.apply_symm_apply p).symm
    rw [Function.comp_apply, h]
    apply Subtype.ext
    change q.1.val * shear q.2 * (x.1.val * shear x.2) =
      (q.1.val * x.1.val) * shear (shearShift q.2 x.1 + x.2)
    rw [shear_add, mul_assoc, ← mul_assoc (shear _), shear_shift_diag hH, mul_assoc, mul_assoc]
  have hm : Continuous (fun x : H × 𝕜 => shearShift q.2 x.1 + x.2) := by
    unfold shearShift
    fun_prop
  have hp : MeasurePreserving a (τ.prod η) (τ.prod η) :=
    (measurePreserving_mul_left τ q.1).skew_product hm.measurable
      (Filter.Eventually.of_forall fun t => map_add_left_eq_self η (shearShift q.2 t))
  change Measure.map (p * ·) ((τ.prod η).map e) = _
  rw [Measure.map_map (measurable_const_mul _) e.measurable, heq,
    ← Measure.map_map e.measurable hp.measurable, hp.map_eq]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem triangular_unitary (g : G) : ∃ q ∈ B, ∃ k ∈ K, g = q * k := by
  obtain ⟨z,k,hk⟩ := project_decomposition g
  let b := shear z * project (shift (height g))
  refine ⟨dilate (Real.log (radius g)) b, ?_, Unitary.toUnits k, k.property, ?_⟩
  · rw [mem_triangular]
    simp [b, dilate, project_val, Matrix.mul_apply, Fin.sum_univ_two, shift, shear_val,
      Matrix.transvection]
  · have h : project g = b * Unitary.toUnits k := hk
    conv => lhs; rw [← dilate_project g, h]
    apply Units.ext
    exact smul_mul_assoc _ _ _ |>.symm

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem compact_unitary : IsCompact (K : Set G) := by
  have h : (K : Set G) = Set.range (Unitary.toUnits : U → G) := by
    ext g
    exact ⟨fun hg => ⟨⟨g.val,hg⟩, Units.ext rfl⟩, by rintro ⟨k,rfl⟩; exact k.property⟩
  rw [h]
  apply isCompact_range
  exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 continuous_subtype_val

/-- Haar factorization with the diagonal coordinate on the left. -/
theorem splitHaar [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (τ : Measure H) [τ.IsHaarMeasure] [SigmaFinite τ] (η : Measure 𝕜) [η.IsAddHaarMeasure]
    (κ : Measure K) [κ.IsHaarMeasure] (hT : ∀ g : G, g ∈ H ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0) :
    ∃ c : ℝ≥0, 0 < c ∧ μ = (c : ℝ≥0∞) • ((η.prod κ).prod τ).map
      (fun x : (𝕜 × K) × H => x.2.val * (shear x.1.1 * x.1.2.val)) := by
  have : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hB : IsClosed (B : Set G) := by
    rw [show (B : Set G) = {g : G | g.val 1 0 = 0} from Set.ext mem_triangular]
    exact isClosed_eq (by fun_prop) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact_unitary
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  have : BorelSpace B := inferInstanceAs (BorelSpace (B : Set G))
  have := splitChart_haar hT τ η
  obtain ⟨c,hc,he⟩ := CompactFactorization.exists_pos_eq_smul_map_mul_prod μ B hB K
    compact_unitary triangular_unitary ((τ.prod η).map (splitChart hT)) κ
  refine ⟨c, hc, ?_⟩
  have hm : Measurable (fun p : B × K => p.1.val * p.2.val) := by fun_prop
  have hn : Measurable (fun x : (𝕜 × K) × H => x.2.val * (shear x.1.1 * x.1.2.val)) :=
    (continuous_subtype_val.comp continuous_snd).measurable.mul
      ((continuous_shear.comp (continuous_fst.comp continuous_fst)).measurable.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).measurable)
  have hp := map_prod_map (τ.prod η) κ (splitChart hT).measurable measurable_id
  rw [Measure.map_id] at hp
  rw [he, hp, Measure.map_map hm ((splitChart hT).measurable.prodMap measurable_id),
    ← Measure.prod_swap (μ := τ), ← Measure.prodAssoc_prod,
    Measure.map_map hn measurable_swap,
    Measure.map_map (hn.comp measurable_swap) MeasurableEquiv.prodAssoc.measurable]
  change (c : ℝ≥0∞) • (_ : Measure G) = _
  congr 2
  funext x
  exact mul_assoc _ _ _

end Langlands.KazhdanPatterson.KPArchRadial
