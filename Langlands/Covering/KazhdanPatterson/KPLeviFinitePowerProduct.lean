import Langlands.Covering.KazhdanPatterson.KPLeviInfinitePower
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-! # A restricted product presentation of the finite determinant-power group -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory Global Filter IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct NumberField
attribute [local instance] trivialCoefficientAction

section Product
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (L H : ∀ i, Subgroup (G i))
local notation "U" => fun i => (L i).comap (H i).subtype

/-- Include the restricted product of subgroups using the induced levels. -/
def restrictedSubgroupMap : (Πʳ i, [↥(H i), (U) i]) →* Πʳ i, [G i, L i] where
  toFun x := ⟨fun i => (x i).val,x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_restrictedSubgroupMap [∀ i, TopologicalSpace (G i)] :
    Continuous (restrictedSubgroupMap L H) := by
  have hm : ∀ᶠ i in cofinite, Set.MapsTo (H i).subtype ((U) i) (L i) :=
    Eventually.of_forall fun _ _ h => h
  exact RestrictedProduct.mapAlong_continuous (fun i => ↥(H i)) G id tendsto_id
    (fun i => (H i).subtype) hm (fun _ => continuous_subtype_val)

theorem restrictedSubgroupMap_single [DecidableEq ι] (i : ι) (x : H i) :
    restrictedSubgroupMap L H (RestrictedProduct.mulSingle U i x) =
      RestrictedProduct.mulSingle L i x.val := by
  apply RestrictedProduct.ext
  intro j
  change (RestrictedProduct.mulSingle U i x j).val = _
  by_cases h : j = i
  · subst j
    simp only [RestrictedProduct.mulSingle_eq_same]
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,RestrictedProduct.mulSingle_eq_of_ne _ _ h]
  rfl
end Product

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- A family of local roots of an idele is automatically restricted. -/
theorem idele_root_of_places (a : Ideles K)
    (h : ∀ v : V, ∃ b : F v, b ^ n = kpAdeleEval v a.val) :
    ∃ b : Ideles K, b ^ n = a := by
  choose b hb using h
  have hi : ∀ᶠ v in cofinite, b v ∈ O v := by
    filter_upwards [(kpNumberFieldAdeleEquiv.symm a.val).property] with v hv
    change kpAdeleEval v a.val ∈ O v at hv
    rw [← hb] at hv
    rcases v with v|v
    · let t : (NumberField.HeightOneSpectrum.adicAbv K v).Completion := b (.inl v)
      have hu := (mem_kpNumberFieldIntegralRings_iff_norm v (t ^ n)).mp hv
      rw [norm_pow] at hu
      exact (mem_kpNumberFieldIntegralRings_iff_norm v t).mpr
        (le_of_not_gt fun hg => hu.not_gt (one_lt_pow₀ hg (NeZero.ne n)))
    · exact Subring.mem_top _
  let y := kpNumberFieldAdeleEquiv (K := K) ⟨b,hi⟩
  have hy : y ^ n = a.val := by
    apply kpNumberFieldAdeleEquiv.symm.injective
    rw [map_pow,show kpNumberFieldAdeleEquiv.symm y = ⟨b,hi⟩ from RingEquiv.symm_apply_apply _ _]
    exact RestrictedProduct.ext _ _ hb
  have hu : IsUnit y := (isUnit_pow_iff (NeZero.ne n)).mp (hy.symm ▸ a.isUnit)
  exact ⟨hu.unit,Units.ext hy⟩

theorem adelicPower_le_idelePower (C : KPTraceCoverData hζ r c) : C.adelicPower ≤ C.idelePower := by
  intro x hx
  apply idele_root_of_places
  intro v
  obtain ⟨a,ha⟩ := (mem_determinantPowerSubgroup _ _ _).mp (hx v)
  refine ⟨a.val,?_⟩
  have he : kpAdelicGLEval r v (kpNumberFieldAdelicProjection C.datum x) = x.right v := by
    rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  rw [← he,kpAdelicGLEval,Matrix.GeneralLinearGroup.map_det] at ha
  exact congrArg Units.val ha

variable (C : KPTraceCoverData hζ (r+1) c)
local notation "T" => C.datum.localCocycle
local notation "L" => C.datum.liftedLevel
local notation "P" => kpNumberFieldAdelicProjection C.datum

/-- At a finite place impose the determinant condition. At infinity allow
only the central kernel, so no scalar is lost under the quotient map. -/
def localFinitePower : ∀ v : V, Subgroup ((T) v).Extension
  | .inl v => (determinantPowerSubgroup n (r+1) (F (.inl v))).comap (projection ((T) (.inl v)))
  | .inr v => (projection ((T) (.inr v))).ker

def localFinitePowerLevel (v : V) : Subgroup (C.localFinitePower v) :=
  ((L) v).comap (C.localFinitePower v).subtype

abbrev FinitePowerProduct := Πʳ v : V, [↥(C.localFinitePower v), C.localFinitePowerLevel v]

local notation "f" => restrictedSubgroupMap L C.localFinitePower

private theorem coverMap_mem_idelePower (x : C.FinitePowerProduct) :
    C.datum.coverMap (f x) ∈ C.idelePower := by
  apply C.adelicPower_le_idelePower
  rintro (v|v)
  · exact (x (.inl v)).property
  · rw [C.datum.coverMap_right_apply]
    have h : (x (.inr v)).val.right = 1 := (x (.inr v)).property
    rw [show (f x (.inr v)).right = 1 from h]
    exact one_mem _

/-- Descent of the restricted product to the kernel of the infinite projection. -/
def finitePowerMap : C.FinitePowerProduct →* C.finiteIdelePower :=
  (((C.datum.coverMap.comp f).codRestrict C.idelePower (C.coverMap_mem_idelePower))).codRestrict _
    fun x => by
      change C.datum.coverMap (f x) ∈ kpFiniteAdelicCover C.datum
      apply mem_kpFiniteAdelicCover_of_eval
      intro v
      rw [kpAdelicGLEval_projection_coverMap]
      exact (x (.inr v)).property

theorem finitePowerMap_surjective : Function.Surjective C.finitePowerMap := by
  intro y
  obtain ⟨x,hx⟩ := C.datum.coverMap_surjective y.val.val
  have h : ∀ v : V, x v ∈ C.localFinitePower v := by
    rintro (v|v)
    · have h := C.idelePower_le_adelicPower y.val.property (.inl v)
      rw [← hx,C.datum.coverMap_right_apply] at h
      exact h
    · have he : AdelicGL.infinite K (r+1) (P y.val.val) = 1 := y.property
      change (x (.inr v)).right = 1
      rw [← kpAdelicGLEval_projection_coverMap C.datum x, hx]
      change Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)
        (AdelicGL.infinite K (r+1) (P y.val.val)) = 1
      rw [he,map_one]
  exact ⟨⟨fun v => ⟨x v,h v⟩,x.property⟩,Subtype.ext (Subtype.ext hx)⟩

theorem continuous_finitePowerMap :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous C.finitePowerMap := by
  let := C.topology
  let := C.datum.adelicTopology
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact C.datum.continuous_coverMap.comp (continuous_restrictedSubgroupMap L C.localFinitePower)

end KPTraceCoverData
end Langlands.KazhdanPatterson
