import Langlands.Covering.KazhdanPatterson.KPTraceSpinConjugation
import Langlands.Covering.KazhdanPatterson.KPTraceLiftedPolar
import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelEntries

/-! # Spin polar coordinates on the positive determinant subgroup -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson
open Matrix Langlands.GeneralLinear Langlands.Archimedean KPArchRadial
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Topology

/-- A real central cover equipped with a compatible compact spin subgroup
containing the whole kernel, and positive triangular coordinates. -/
structure RealSpinCover (m : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    extends RealTriangularLift m G where
  covering : IsCoveringMap proj
  surjective : Function.Surjective proj
  central : proj.ker ≤ Subgroup.center G
  j : RealCliffordSpin m →* G
  continuous_j : Continuous j
  injective_j : Function.Injective j
  proj_j : ∀ s, (proj (j s)).val = (realCliffordSpinProjection m s).val
  kernel : proj.ker ≤ j.range

namespace RealSpinCover
variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (C : RealSpinCover m G)
local notation "Spin" => (RealCliffordSpin m)
local notation "πₛ" => (realCliffordSpinProjection m)
local notation "SO" => (specialOrthogonalGroup (Fin m) ℝ)
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "Z" => (UpperEntryPair m → ℝ)

/-- Preimage of the subgroup of positive determinant. -/
def positive : Subgroup G where
  carrier := {g | 0 < (C.proj g).val.det}
  one_mem' := by simp
  mul_mem' := by
    intro a b (ha : 0 < (C.proj a).val.det) (hb : 0 < (C.proj b).val.det)
    change 0 < (C.proj (a*b)).val.det
    rw [map_mul, Units.val_mul, det_mul]
    exact mul_pos ha hb
  inv_mem' := by
    intro a (ha : 0 < (C.proj a).val.det)
    change 0 < (C.proj a⁻¹).val.det
    rw [map_inv, GeneralLinearGroup.coe_inv, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr ha

theorem mem_positive (g : G) : g ∈ C.positive ↔ 0 < (C.proj g).val.det := Iff.rfl

theorem isOpen_positive : IsOpen (C.positive : Set G) :=
  isOpen_lt continuous_const (Units.continuous_val.comp C.continuous_proj).matrix_det

theorem lift_mem_positive (x : A × N) : C.lift x ∈ C.positive := by
  rw [mem_positive, C.proj_lift, Units.val_mul]
  have h := (isPosUpper_torus x.1).mul (isPosUpper_of_mem_upperUnipotent x.2.property)
  rw [det_of_isUpperTriangular h.1]
  exact Finset.prod_pos fun i _ => h.2 i

theorem j_orthogonal (s : Spin) : (C.proj (C.j s)).valᵀ * (C.proj (C.j s)).val = 1 := by
  rw [C.proj_j]
  exact (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp (πₛ s).property).1

theorem j_mem_positive (s : Spin) : C.j s ∈ C.positive := by
  rw [mem_positive, C.proj_j, (mem_specialOrthogonalGroup_iff.mp (πₛ s).property).2]
  exact zero_lt_one

theorem mem_range_of_rotation {g : G} (h : (C.proj g).val ∈ SO) : g ∈ C.j.range := by
  obtain ⟨s,hs⟩ := realCliffordSpinProjection_surjective m ⟨_,h⟩
  have he : C.proj (C.j s) = C.proj g := Units.ext (by rw [C.proj_j, hs])
  have ha : (C.j s)⁻¹ * g ∈ C.proj.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using C.j.range.mul_mem (show C.j s ∈ C.j.range from ⟨s,rfl⟩) (C.kernel ha)

/-- Triangular times spin decomposition on the positive determinant subgroup. -/
theorem exists_lift_mul_spin (g : G) (hg : g ∈ C.positive) : ∃ x s, g = C.lift x * C.j s := by
  let x := RealTriangularLift.coordinates (C.proj g)
  let k := (C.lift x)⁻¹ * g
  have hk : C.proj k = (kpart (C.proj g)).val := by
    rw [show k = _ from rfl, map_mul, map_inv, inv_mul_eq_iff_eq_mul]
    exact (C.lift_kpart g).symm
  have hp : 0 < (C.proj k).val.det := C.positive.mul_mem (C.positive.inv_mem (C.lift_mem_positive x)) hg
  have ho : (C.proj k).val ∈ orthogonalGroup (Fin m) ℝ := by rw [hk]; exact (kpart _).property
  have hd := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).mp ho)
  rw [det_mul, det_transpose, det_one, ← pow_two] at hd
  have hs := C.mem_range_of_rotation (g := k) (mem_specialOrthogonalGroup_iff.mpr
    ⟨ho, (sq_eq_one_iff.mp hd).resolve_right (by linarith)⟩)
  obtain ⟨s,hs⟩ := hs
  exact ⟨x,s,by rw [hs]; exact (mul_inv_cancel_left _ _).symm⟩

/-- Spin coordinate of the lifted polar factor, used on the positive determinant subgroup. -/
def spin (g : G) : Spin := Function.invFun C.j (C.polarLift C.covering g)

theorem j_spin {g : G} (hg : g ∈ C.positive) : C.j (C.spin g) = C.polarLift C.covering g := by
  apply Function.invFun_eq
  apply C.mem_range_of_rotation
  rw [C.proj_polarLift]
  exact mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' _ _).mpr (realPolar_orthogonal (C.proj g).isUnit), realPolar_det_pos hg⟩

theorem proj_spin {g : G} (hg : g ∈ C.positive) : (πₛ (C.spin g)).val = realPolar (C.proj g).val := by
  rw [← C.proj_j, C.j_spin hg, C.proj_polarLift]

theorem spin_diagonal (t : A) : C.spin (C.lift (t,1)) = 1 := by
  apply C.injective_j
  rw [C.j_spin (C.lift_mem_positive _), map_one, C.polarLift_diagonal]

theorem entry_mem_positive (t : A) (z : Z) : C.entry t z ∈ C.positive := C.lift_mem_positive _

variable [IsTopologicalGroup G]

theorem reflections : C.HasSpinReflections C.j :=
  RealTriangularLift.hasSpinReflections_of_central C.covering C.surjective C.central
    C.continuous_j C.proj_j

theorem spin_mul {g : G} (hg : g ∈ C.positive) (s r : Spin) :
    C.spin (C.j s * g * C.j r) = s * C.spin g * r := by
  apply C.injective_j
  rw [C.j_spin (C.positive.mul_mem (C.positive.mul_mem (C.j_mem_positive s) hg) (C.j_mem_positive r)),
    map_mul, map_mul, C.j_spin hg, C.polarLift_orthogonal_mul _ _ _ _ (C.j_orthogonal s) (C.j_orthogonal r)]

variable [T2Space G]

theorem continuous_spin_comp {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf : Continuous f) (h : ∀ x, f x ∈ C.positive) : Continuous (fun x => C.spin (f x)) := by
  apply (C.continuous_j.isClosedEmbedding C.injective_j).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, C.j_spin (h _)]
  exact (C.continuous_polarLift C.covering).comp hf

/-- Restriction to the lifted triangular slices gives the normalized spin lift of the polar part. -/
theorem isSpinTriangular (t : A) : IsSpinTriangular (Real.exp ∘ t) (fun z => C.spin (C.entry t z)) := by
  refine ⟨C.continuous_spin_comp (C.continuous_entry t) (C.entry_mem_positive t), ?_, ?_⟩
  · have he : (upperEntryCoordinates m (K := ℝ)).symm 0 = 1 := by
      apply (upperEntryCoordinates m (K := ℝ)).injective
      rw [Homeomorph.apply_symm_apply]
      funext p
      rw [upperEntryCoordinates_apply, OneMemClass.coe_one, Units.val_one, Matrix.one_apply,
        ite_eq_right (ne_of_lt p.2)]
      rfl
    simpa only [RealTriangularLift.entry, Pi.zero_apply, mul_zero,
      show (fun _ : UpperEntryPair m => (0 : ℝ)) = 0 from rfl, he] using C.spin_diagonal t
  · intro z
    rw [C.proj_spin (C.entry_mem_positive t z), C.proj_entry]

end RealSpinCover
end Langlands.KazhdanPatterson
