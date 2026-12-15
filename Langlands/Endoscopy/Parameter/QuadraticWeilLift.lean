import Langlands.LocalFactor.DeligneHenniartVirtualReduction
import Langlands.LocalFactor.CommonClosureWeilDeligne
import Mathlib.GroupTheory.IndexNormal

/-! # Conjugation by a quadratic Weil lift in a common closure -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Weil.Local

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A choice of `w` in the nontrivial coset of the fixing subgroup for a quadratic field.
The element `s` acting by left conjugation in AGIKMS is `w⁻¹`. -/
structure QuadraticWeilLift where
  degree : Module.finrank F.Carrier E.field = 2
  w : localWeilGroup F
  outside : w ∉ weilSubgroup F E

namespace QuadraticWeilLift

theorem nonempty_iff : Nonempty (QuadraticWeilLift F E) ↔ Module.finrank F.Carrier E.field = 2 := by
  refine ⟨fun ⟨s⟩ => s.degree, fun h => ?_⟩
  have hi := (NonabelianSystem.DeligneHenniart.weilSubgroup_index F E).trans h
  obtain ⟨w, hw, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  exact ⟨⟨h, w, hw⟩⟩

variable {F E} (s : QuadraticWeilLift F E)

include s in
theorem index : (weilSubgroup F E).index = 2 :=
  (NonabelianSystem.DeligneHenniart.weilSubgroup_index F E).trans s.degree

/-- Mok's action `x ↦ w⁻¹ x w` on the Weil factor. -/
def action : MulAut (weilSubgroup F E) :=
  letI := Subgroup.normal_of_index_eq_two s.index
  MulAut.conjNormal s.w⁻¹

theorem action_val (x : weilSubgroup F E) : (s.action x).val = s.w⁻¹ * x.val * s.w := by
  let := Subgroup.normal_of_index_eq_two s.index
  rw [action, MulAut.conjNormal_apply, inv_inv]

theorem continuous_action : Continuous s.action := by
  apply Continuous.subtype_mk
  change Continuous (fun x : weilSubgroup F E => (s.action x).val)
  simp_rw [action_val]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- The element of the fixing subgroup that enters the twisted symmetry identity. -/
def square : weilSubgroup F E := ⟨s.w ^ 2, Subgroup.sq_mem_of_index_two s.index _⟩

theorem action_square : s.action s.square = s.square := by
  apply Subtype.ext
  rw [action_val]
  change s.w⁻¹ * s.w ^ 2 * s.w = s.w ^ 2
  group

theorem action_action (x : weilSubgroup F E) :
    s.action (s.action x) = s.square⁻¹ * x * s.square := by
  apply Subtype.ext
  rw [action_val, action_val]
  change s.w⁻¹ * (s.w⁻¹ * x.val * s.w) * s.w = (s.w ^ 2)⁻¹ * x.val * s.w ^ 2
  simp [pow_two, mul_assoc]

theorem norm_action (x : weilSubgroup F E) : normCharacter F E (s.action x) = normCharacter F E x := by
  change localNormCharacter F (s.action x).val = localNormCharacter F x.val
  rw [action_val, map_mul, map_mul, map_inv]
  rw [mul_comm _ (localNormCharacter F x.val), mul_assoc, inv_mul_cancel, mul_one]

/-- Right translation of the lift by a member of the fixing subgroup. -/
def translate (a : weilSubgroup F E) : QuadraticWeilLift F E where
  degree := s.degree
  w := s.w * a.val
  outside := by simpa [Subgroup.mul_mem_iff_of_index_two s.index, a.property] using s.outside

theorem exists_translate (t : QuadraticWeilLift F E) : ∃ a, s.translate a = t := by
  have ha : s.w⁻¹ * t.w ∈ weilSubgroup F E := by
    simp [Subgroup.mul_mem_iff_of_index_two s.index, s.outside, t.outside]
  refine ⟨⟨_, ha⟩, ?_⟩
  cases t
  simp [translate]

theorem translate_injective : Function.Injective s.translate := by
  intro a b h
  apply Subtype.ext
  exact mul_left_cancel (show s.w * a.val = s.w * b.val from congrArg QuadraticWeilLift.w h)

theorem translate_action (a x : weilSubgroup F E) :
    (s.translate a).action x = a⁻¹ * s.action x * a := by
  apply Subtype.ext
  rw [action_val, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, action_val]
  simp [translate, mul_assoc]

theorem translate_square (a : weilSubgroup F E) :
    (s.translate a).square = s.square * s.action a * a := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, action_val]
  change (s.w * a.val) ^ 2 = s.w ^ 2 * (s.w⁻¹ * a.val * s.w) * a.val
  group
  simp [pow_two, mul_assoc]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
