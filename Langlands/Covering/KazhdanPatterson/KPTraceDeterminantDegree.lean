import Langlands.Covering.KazhdanPatterson.KPTraceCosetConvolution
import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization

/-! # The determinant modulo integral units at a spherical place -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open GeneralLinear (determinant scalar)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection)
open private det_mem_unitGroup_of_mem_integral scalar_mem_integral_of_unit_det_mul
  from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "K" => integralSubgroup (Fin r) (FML.ringOfIntegers F)

/-- The degree of a matrix, valued in the multiplicative group modulo integral units. -/
def kpTraceDeterminantDegree (F : Type) [Field F] [ValuativeRel F] (r : ℕ) :
    GeneralLinear r F →* Fˣ ⧸ FML.unitGroup F :=
  (QuotientGroup.mk' (FML.unitGroup F)).comp determinant

local notation "d" => kpTraceDeterminantDegree F r

theorem kpTraceDeterminantDegree.integral {x : G} (hx : x ∈ K) : d x = 1 :=
  (QuotientGroup.eq_one_iff (determinant x)).mpr (det_mem_unitGroup_of_mem_integral hx)

theorem kpTraceDeterminantDegree.scalar_mem (hr : 0 < r) {a : Fˣ} (ha : d (scalar a) = 1) :
    scalar a ∈ K := by
  apply scalar_mem_integral_of_unit_det_mul hr (K).one_mem
  rw [one_mul]
  exact (QuotientGroup.eq_one_iff (determinant (scalar a : G))).mp ha

theorem kpTraceCentralKernel.linear (hr : 0 < r) (χ : Fˣ →* ℂˣ) :
    kpTraceCentralKernel K scalar χ d :=
  ⟨fun _ hx => kpTraceDeterminantDegree.integral hx,
   fun _ h _ => kpTraceDeterminantDegree.scalar_mem hr h⟩

variable [TopologicalSpace F]

theorem kpTraceCentralKernel.cover (hr : 0 < r)
    (σ : CentralTwoCocycle G (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
    (hD : D.base.toSubgroup = K) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (χ : Subgroup.center σ.Extension →* ℂˣ)
    (hε : ∀ a, χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
    (hu : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χ z = 1) :
    kpTraceCentralKernel D.lift.range (Subgroup.center σ.Extension).subtype χ
      ((d).comp (projection σ)) := by
  constructor
  · rintro _ ⟨k, rfl⟩
    rw [MonoidHom.comp_apply, D.projects]
    exact kpTraceDeterminantDegree.integral (hD ▸ k.property)
  intro z hz hχ
  have hp : projection σ z.val ∈ D.base.toSubgroup := by
    rw [hD]
    have hc := σ.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨a, ha⟩ := hc
    change scalar a = projection σ z.val at ha
    change d (projection σ z.val) = 1 at hz
    rw [← ha] at hz ⊢
    exact kpTraceDeterminantDegree.scalar_mem hr hz
  let k : D.base := ⟨projection σ z.val, hp⟩
  let b := z.val * (D.lift k)⁻¹
  have hb : projection σ b = 1 := by
    rw [map_mul, map_inv, D.projects]
    exact mul_inv_cancel _
  let w : Subgroup.center σ.Extension := ⟨inl σ b.left, σ.inl_mem_center b.left⟩
  have hw : w.val = b := NormalizedTwoCocycle.Extension.ext rfl hb.symm
  have hk : (w⁻¹ * z).val = D.lift k := by
    change w.val⁻¹ * z.val = _
    rw [hw]
    unfold b
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have h := hu (w⁻¹ * z) ⟨k, hk.symm⟩
  rw [map_mul, map_inv, hχ, mul_one, inv_eq_one, show χ w = ε.val b.left from hε _] at h
  have ha : b.left = 1 := ε.property (h.trans (map_one ε.val).symm)
  have hw1 : w = 1 := Subtype.ext (by
    change inl σ b.left = 1
    rw [ha, map_one])
  rw [hw1, inv_one, one_mul] at hk
  exact ⟨k, hk.symm⟩

end Langlands.KazhdanPatterson
