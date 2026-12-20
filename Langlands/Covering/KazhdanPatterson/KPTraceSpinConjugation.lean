import Langlands.Covering.KazhdanPatterson.KPTraceSpinAverage
import Langlands.Covering.KazhdanPatterson.RealSLRetraction
import Langlands.Covering.KazhdanPatterson.TypeASteinberg

/-! # Conjugation of the compact spin group by coordinate reflections -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open Matrix CliffordAlgebra Langlands.QuadraticForm.CliffordSpinLift
open Langlands.Covering.BrylinskiDeligne
open scoped unitInterval
attribute [local instance] starRingOfComm

variable {m : ℕ}
local notation "SL" => (SpecialLinearGroup (Fin m) ℝ)
local notation "SO" => (specialOrthogonalGroup (Fin m) ℝ)
local notation "Spin" => (RealCliffordSpin m)
local notation "πₛ" => (realCliffordSpinProjection m)
local notation "Q" => (realSpinForm m)
local notation "e" => (fun i => ι Q (Pi.basisFun ℝ (Fin m) i))

/-- Contract the root parameters and use generation by transvections. -/
theorem joined_one_realSL (g : SL) : Joined 1 g := by
  cases m with
  | zero => rw [Subsingleton.elim g 1]
  | succ r =>
    let q := typeASteinbergProjection r ℝ
    let H : Subgroup (TypeASteinbergGroup r ℝ) :=
      { carrier := {x | Joined 1 (q x)}
        one_mem' := by change Joined 1 (q 1); rw [map_one]
        mul_mem' := by
          intro a b (ha : Joined 1 (q a)) (hb : Joined 1 (q b))
          change Joined 1 (q (a*b))
          simpa using ha.mul hb
        inv_mem' := by
          intro a (ha : Joined 1 (q a))
          change Joined 1 (q a⁻¹)
          simpa using ha.inv }
    have hh : ⊤ ≤ H := by
      rw [← PresentedGroup.closure_range_of]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨⟨α,t⟩,rfl⟩
      change Joined 1 (typeASteinbergProjection r ℝ (SteinbergGroup.rootGenerator (typeASteinbergData r) α t))
      rw [typeASteinbergProjection_rootGenerator]
      have h : Continuous (typeARootPoint (F := ℝ) α) := by
        apply continuous_induced_rng.mpr
        change Continuous (fun a : ℝ => (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) + single α.1.1 α.1.2 a)
        refine continuous_const.add (continuous_matrix fun i j => ?_)
        simp only [single_apply]
        split <;> fun_prop
      simpa only [typeARootPoint, SpecialLinearGroup.transvection_coeff_zero] using
        (PathConnectedSpace.joined (0 : ℝ) t).map h
    obtain ⟨x,rfl⟩ := typeASteinbergProjection_surjective r ℝ g
    exact hh (Subgroup.mem_top x)

/-- The Iwasawa retraction turns a path in the special linear group into a path of rotations. -/
theorem joined_one_realSO (k : SO) : Joined 1 k := by
  let D := realSLRetraction m
  have h := (joined_one_realSL (realSOInclusion m k)).map D.retract.continuous
  rw [D.retract_inclusion, ← (realSOInclusion m).map_one, D.retract_inclusion] at h
  exact h

/-- Any spin element is reached by a path from one up to a scalar sign. -/
theorem exists_realSpin_path (s : Spin) :
    ∃ (p : C(I, Spin)) (a : rootsOfUnity 2 ℝ), p 0 = 1 ∧ s = p 1 * realCliffordSpinScalar m a := by
  obtain ⟨γ⟩ := joined_one_realSO (πₛ s)
  obtain ⟨p,hp,h₀⟩ := (realCliffordSpinProjection_isCoveringMap m).exists_path_lifts
    γ.toContinuousMap 1 (by simp)
  have he : πₛ (p 1) = πₛ s := (congrFun hp 1).trans γ.target
  have ha : (p 1)⁻¹ * s ∈ (realCliffordSpinScalar m).range := by
    rw [range_realCliffordSpinScalar, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  obtain ⟨a,ha⟩ := ha
  exact ⟨p, a, h₀, by rw [ha, mul_inv_cancel_left]⟩

/-- Conjugate rotations by the reflection reversing coordinate `i`. -/
def realReflectSO (i : Fin m) : C(SO, SO) where
  toFun k := by
    refine ⟨realSpinReflection i * k.val * realSpinReflection i, mem_specialOrthogonalGroup_iff.mpr ?_⟩
    obtain ⟨hk, hd⟩ := mem_specialOrthogonalGroup_iff.mp k.property
    constructor
    · have h := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hk
      have hr : (realSpinReflection i)ᵀ = realSpinReflection i := diagonal_transpose _
      apply (mem_orthogonalGroup_iff' (Fin m) ℝ).mpr
      simp only [transpose_mul, hr, mul_assoc]
      rw [← mul_assoc (realSpinReflection i) (realSpinReflection i), realSpinReflection_sq,
        one_mul, ← mul_assoc k.valᵀ, h, one_mul, realSpinReflection_sq]
    · rw [det_mul, det_mul, hd, mul_one, ← det_mul, realSpinReflection_sq, det_one]
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

@[simp] theorem realReflectSO_one (i : Fin m) : realReflectSO i 1 = 1 := by
  apply Subtype.ext
  change realSpinReflection i * 1 * realSpinReflection i = 1
  rw [mul_one, realSpinReflection_sq]

theorem realReflectSO_mul (i : Fin m) (k : SO) :
    realSpinReflection i * k.val = (realReflectSO i k).val * realSpinReflection i := by
  change _ = realSpinReflection i * k.val * realSpinReflection i * realSpinReflection i
  rw [mul_assoc, realSpinReflection_sq, mul_one]

namespace RealTriangularLift
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : RealTriangularLift m G} {j : RealCliffordSpin m →* G}

/-- In a central cover, conjugation by any lift of a reflection acts on the spin
subgroup by the corresponding Clifford conjugation. -/
theorem spin_conjugation (hp : IsCoveringMap D.proj) (hc : D.proj.ker ≤ Subgroup.center G)
    (hj : Continuous j) (hv : ∀ s, (D.proj (j s)).val = (πₛ s).val)
    (i : Fin m) (d : G) (hd : D.proj d = realReflectionGL i) (s : Spin) :
    ∃ r : Spin, d * j s = j r * d ∧
      (unit Q r : CliffordAlgebra Q) = e i * (unit Q s : CliffordAlgebra Q) * e i := by
  obtain ⟨p,a,h₀,rfl⟩ := exists_realSpin_path s
  let γ := (realReflectSO i).comp
    ((⟨πₛ, continuous_realCliffordSpinProjection m⟩ : C(Spin, SO)).comp p)
  obtain ⟨q,hq,hq₀⟩ := (realCliffordSpinProjection_isCoveringMap m).exists_path_lifts γ 1
    (by simp [γ, h₀])
  have hr (t : I) : realSpinReflection i * (πₛ (p t)).val =
      (πₛ (q t)).val * realSpinReflection i := by
    rw [show πₛ (q t) = realReflectSO i (πₛ (p t)) from congrFun hq t, realReflectSO_mul]
  have he : (fun t => d * j (p t)) = (fun t => j (q t) * d) := by
    refine hp.eq_of_comp_eq (continuous_const.mul (hj.comp p.continuous))
      ((hj.comp q.continuous).mul continuous_const) ?_ 0 ?_
    · funext t
      apply Units.ext
      simp only [Function.comp_apply, map_mul, Units.val_mul, hd, hv]
      exact hr t
    · simp [h₀,hq₀]
  have hk : realCliffordSpinScalar m a ∈ (πₛ).ker := by
    rw [← range_realCliffordSpinScalar]
    exact ⟨a,rfl⟩
  have ha : j (realCliffordSpinScalar m a) ∈ D.proj.ker := by
    apply Units.ext
    rw [hv, MonoidHom.mem_ker.mp hk]
    rfl
  refine ⟨q 1 * realCliffordSpinScalar m a, ?_, ?_⟩
  · have h₁ : d * j (p 1) = j (q 1) * d := congrFun he 1
    rw [map_mul, map_mul, ← mul_assoc, h₁, mul_assoc, Subgroup.mem_center_iff.mp (hc ha) d,
      ← mul_assoc]
  · have hu := realSpinUnit_reflection i p.continuous q.continuous 0 h₀ hq₀ hr 1
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hu, realCliffordSpinScalar,
      unit_scalar, mul_assoc, ← Algebra.commutes _ (e i)]
    simp only [mul_assoc]

theorem hasSpinReflections_of_central (hp : IsCoveringMap D.proj) (hs : Function.Surjective D.proj)
    (hc : D.proj.ker ≤ Subgroup.center G) (hj : Continuous j)
    (hv : ∀ s, (D.proj (j s)).val = (πₛ s).val) : D.HasSpinReflections j := by
  refine ⟨hp, fun i s => ?_⟩
  obtain ⟨d,hd⟩ := hs (realReflectionGL i)
  obtain ⟨r,hr⟩ := spin_conjugation hp hc hj hv i d hd s
  exact ⟨d,r,hd,hr⟩

end RealTriangularLift
end Langlands.KazhdanPatterson
