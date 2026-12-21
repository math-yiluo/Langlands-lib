import Langlands.Covering.KazhdanPatterson.KPTraceSpinCartan
import Langlands.Covering.KazhdanPatterson.KPTraceSpinTest

/-! # The finite subgroup over the real diagonal signs -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open CliffordAlgebra Matrix Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Langlands.QuadraticForm (cliffordOrthogonalBasis cliffordOrthogonalBasis_apply)
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {m : ℕ}
local notation "Q" => (realSpinForm m)
local notation "A" => (CliffordAlgebra Q)
local notation "Spin" => (RealCliffordSpin m)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))
local notation "b" => (realSpinBasis m)
local notation "πₛ" => (realCliffordSpinProjection m)

private theorem spinIota_injective : Function.Injective (ι Q) := by
  intro x y h
  have he := congrArg (CliffordAlgebra.equivExterior Q) h
  change changeForm changeForm.associated_neg_proof (ι Q x) =
    changeForm changeForm.associated_neg_proof (ι Q y) at he
  rw [changeForm_ι, changeForm_ι] at he
  exact (ExteriorAlgebra.ι_inj ℝ x y).mp he

theorem realSpinUnit_injective : Function.Injective (unit Q) := by
  intro x y h
  refine Subtype.ext (Prod.ext h ?_)
  change vectorAction Q x = vectorAction Q y
  apply LinearEquiv.ext
  intro v
  apply spinIota_injective
  rw [← unit_conj_vector, ← unit_conj_vector, h]

theorem realSpinBasis_reflect (S : RealSpinIndex m) (i : Fin m) :
    e i * (unit Q (b S)⁻¹ : A) * e i =
      (if i ∈ S.val then -1 else (1 : ℝ)) • (unit Q (b S)⁻¹ : A) := by
  apply (E).repr.injective
  ext T
  change (E).coord T _ = (E).coord T _
  rw [← involute_unit Q (b S)⁻¹, realCliffordScalar_reflect_coord, involute_unit,
    realSpinBasis_inv_unit, map_smul]
  by_cases h : T = S.val
  · subst T; simp
  · simp [Module.Basis.coord_apply, h]

theorem realSpinBasis_inv_projection (S : RealSpinIndex m) :
    (πₛ (b S)⁻¹).val = diagonal (fun i => if i ∈ S.val then -1 else 1) := by
  let u := fun i => if i ∈ S.val then -1 else (1 : ℝ)
  have hv (i : Fin m) : vectorAction Q (b S)⁻¹ (B i) = u i • B i := by
    apply spinIota_injective
    apply (Units.mul_left_inj (unit Q (b S)⁻¹)).mp
    rw [← unit_mul_vector, map_smul, smul_mul_assoc]
    have he := congrArg (fun z : A => e i * z) (realSpinBasis_reflect S i)
    dsimp only at he
    rw [← mul_assoc, ← mul_assoc, ι_sq_scalar, realSpinForm_basis, map_one, one_mul,
      mul_smul_comm] at he
    exact he
  rw [realCliffordSpinProjection_val]
  ext i j
  rw [LinearMap.toMatrix'_apply, ← Pi.basisFun_apply]
  change vectorAction Q (b S)⁻¹ (B j) i = _
  rw [hv]
  by_cases h : i = j <;> simp [h, u]

namespace RealSpinCover
variable {G : Type*} [Group G] [TopologicalSpace G] (C : RealSpinCover m G)

private theorem diag_sq {u : Fin m → ℝ} (hu : ∀ i, u i * u i = 1) :
    diagonal u * diagonal u = 1 := by
  rw [diagonal_mul_diagonal, show (fun i => u i * u i) = fun _ => 1 from funext hu,
    diagonal_one]

/-- All lifts of the coordinate sign matrices. -/
def signs : Subgroup G where
  carrier := {g | ∃ u : Fin m → ℝ, (∀ i, u i * u i = 1) ∧ (C.proj g).val = diagonal u}
  one_mem' := ⟨fun _ => 1, fun _ => one_mul _, by rw [map_one, Units.val_one, diagonal_one]⟩
  mul_mem' := by
    rintro g h ⟨u,hu,hg⟩ ⟨v,hv,hh⟩
    refine ⟨fun i => u i * v i, fun i => ?_, ?_⟩
    · rw [mul_mul_mul_comm, hu, hv, one_mul]
    · rw [map_mul, Units.val_mul, hg, hh, diagonal_mul_diagonal]
  inv_mem' := by
    rintro g ⟨u,hu,hg⟩
    refine ⟨u,hu,?_⟩
    rw [map_inv, inv_eq_of_mul_eq_one_right (show C.proj g * C.proj g = 1 from
      Units.ext (by rw [Units.val_mul, hg, diag_sq hu, Units.val_one])), hg]

theorem signs_le : C.signs ≤ C.orthogonal := by
  rintro g ⟨u,hu,hg⟩
  rw [C.mem_orthogonal, hg, diagonal_transpose, diag_sq hu]

theorem reflection_mem_signs {g : G} {i : Fin m} (h : C.proj g = realReflectionGL i) :
    g ∈ C.signs := by
  refine ⟨fun j => if i = j then -1 else 1, fun j => ?_, by rw [h]; rfl⟩
  dsimp only
  split <;> norm_num

theorem basis_mem_signs (S : RealSpinIndex m) : C.j (b S) ∈ C.signs := by
  apply (C.signs.inv_mem_iff).mp
  rw [← map_inv]
  refine ⟨fun i => if i ∈ S.val then -1 else 1, fun i => ?_, ?_⟩
  · dsimp only
    split <;> norm_num
  · rw [C.proj_j, realSpinBasis_inv_projection]

instance signs_finite : Finite C.signs := by
  let f := fun g => (C.proj g).val
  let p := fun t : Fin m → Bool => Function.invFun f
    (diagonal (fun i => if t i then -1 else 1))
  let a := C.j.comp (realCliffordSpinScalar m)
  apply Set.finite_coe_iff.mpr
  refine (Set.finite_range (fun x : (Fin m → Bool) × rootsOfUnity 2 ℝ => a x.2 * p x.1)).subset ?_
  rintro g ⟨u,hu,hg⟩
  let t := fun i => decide (u i = -1)
  have ht : (fun i => if t i then (-1 : ℝ) else 1) = u := by
    funext i
    rcases sq_eq_one_iff.mp (show u i ^ 2 = 1 by rw [sq, hu]) with h|h <;> norm_num [t,h]
  have hp : C.proj (p t) = C.proj g := by
    apply Units.ext
    change f (Function.invFun f (diagonal (fun i => if t i then -1 else 1))) = f g
    rw [ht, ← hg]
    exact Function.invFun_eq ⟨g,rfl⟩
  have hk : g * (p t)⁻¹ ∈ C.proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hp, mul_inv_cancel]
  rw [C.kernel_eq] at hk
  obtain ⟨z,hz⟩ := hk
  exact ⟨(t,z), show a z * p t = g by rw [show a z = _ from hz, inv_mul_cancel_right]⟩

variable [IsTopologicalGroup G]

/-- An even basis element and its inverse are conjugate by a lifted sign matrix. -/
theorem basis_inv_conjugate (S : RealSpinIndex m) :
    ∃ d ∈ C.signs, (C.j (b S))⁻¹ = d * C.j (b S) * d⁻¹ := by
  by_cases hs : b S = (b S)⁻¹
  · exact ⟨1, C.signs.one_mem, by rw [← map_inv, ← hs, one_mul, inv_one, mul_one]⟩
  have hn : S.val.Nonempty := by
    by_contra he
    apply hs
    apply realSpinUnit_injective
    apply Units.ext
    rw [realSpinBasis_unit, realSpinBasis_inv_unit, Finset.not_nonempty_iff_eq_empty.mp he]
    simp [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  obtain ⟨i,hi⟩ := hn
  obtain ⟨u,hu,hg⟩ := C.basis_mem_signs S
  have hk : b S * b S ∈ (πₛ).ker := by
    apply Subtype.ext
    rw [← C.proj_j, map_mul, map_mul, Units.val_mul, hg, diag_sq hu]
    rfl
  rw [← range_realCliffordSpinScalar] at hk
  obtain ⟨a,ha⟩ := hk
  have ha' : b S = realCliffordSpinScalar m a * (b S)⁻¹ := by
    rw [ha, mul_inv_cancel_right]
  have hneg : (a.val : ℝ) = -1 := by
    have hsq : (a.val : ℝ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp a.property, Units.val_one]
    apply (sq_eq_one_iff.mp hsq).resolve_left
    intro he
    have h : a = 1 := Subtype.ext (Units.ext he)
    rw [h, map_one, one_mul] at ha'
    exact hs ha'
  obtain ⟨d,r,hd,hr,he⟩ := C.reflections.2 i (b S)⁻¹
  have hr' : r = b S := by
    apply realSpinUnit_injective
    apply Units.ext
    rw [he, realSpinBasis_reflect, ite_eq_left hi]
    conv_rhs => rw [ha', map_mul, Units.val_mul, realCliffordSpinScalar, unit_scalar, hneg,
      map_neg, map_one, neg_mul, one_mul]
    rw [neg_one_smul]
  refine ⟨d,C.reflection_mem_signs hd,?_⟩
  rw [hr', map_inv] at hr
  have he' := congrArg Inv.inv (show d * (C.j (b S))⁻¹ * d⁻¹ = C.j (b S) by
    rw [hr, mul_inv_cancel_right])
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using he'.symm

theorem signs_commute {g : G} (hg : g ∈ C.signs) {x : G} (hx : x ∈ C.diagonalSet) :
    Commute g x := by
  obtain ⟨u,_,hu⟩ := hg
  obtain ⟨t,rfl⟩ := hx
  let q := fun s : Fin m → ℝ => C.lift (s,1)
  have hq : Continuous q := C.continuous_lift.comp (continuous_id.prodMk continuous_const)
  have he : (fun s => g * q s) = (fun s => q s * g) := by
    refine C.covering.eq_of_comp_eq (continuous_const.mul hq) (hq.mul continuous_const) ?_ 0 ?_
    · funext s
      apply Units.ext
      simp only [Function.comp_apply, q, map_mul, Units.val_mul, C.proj_lift, Subgroup.coe_one,
        mul_one, hu, torus_val, diagonal_mul_diagonal]
      simp [mul_comm]
    · simp [q,C.lift_one]
  exact congrFun he t

end RealSpinCover
end Langlands.KazhdanPatterson
