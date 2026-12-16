import Langlands.Global.GeneralLinearResidualDatumWeylOrder
import Langlands.Global.GeneralLinearResidualDatumMatchingIndex
import Langlands.Global.GeneralLinearResidualIntervalGramSpan

/-! # The Weyl support consists of all size-preserving permutations -/
noncomputable section
open NumberField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)

theorem mem_weylSlots_iff (w : Equiv.Perm (Fin b)) : w ∈ C.weylSlots hc ↔ ∀ j, d (w j) = d j := by
  constructor
  · intro hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    exact C.weylSlot_size hc i
  · intro hw
    have hs (j) : d (w⁻¹ j) = d j := by
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hw (w⁻¹ j)).symm
    obtain ⟨e, he⟩ := C.matching
    let k := datumMatchingIndex (cuspidalDatumShape d hd) w⁻¹ F (fun j => congrArg Nat.succ (hs j))
    let i := e.symm k
    have h : C.weylOrder hc i = w⁻¹ := by
      apply C.weylOrder_eq_of_class hc i _ hs
      rw [← he i, show e i = k from e.apply_symm_apply k]
      rfl
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change (C.weylOrder hc i)⁻¹ = w
    rw [h, inv_inv]

theorem swap_mem_weylSlots {w : Equiv.Perm (Fin b)} (hw : w ∈ C.weylSlots hc)
    {i j : Fin b} (hij : d i = d j) : w * Equiv.swap i j ∈ C.weylSlots hc := by
  rw [C.mem_weylSlots_iff] at hw ⊢
  intro k
  rw [Equiv.Perm.mul_apply, hw]
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left, hij]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, hij]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

local notation "W" => Equiv.Perm (Fin b)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

private theorem targetMatrix_eq_of_slot (i j : Fin C.l) (k l : Fin b)
    (h : C.weylSlot hc i k = C.weylSlot hc j l) :
    C.targetMatrix i k = C.targetMatrix j l := by
  change (C.weylOrder hc i).symm k = (C.weylOrder hc j).symm l at h
  rw [C.weylOrder_eq_chosen hc, C.weylOrder_eq_chosen hc] at h
  funext m
  unfold targetMatrix
  rw [h]

theorem laplaceWeight_eq_of_slot {w v : W} (hw : w ∈ C.weylSlots hc)
    (hv : v ∈ C.weylSlots hc) (f : Y → ℂ) {s : Z} (he : s ∘ (w⁻¹ : W) = s ∘ (v⁻¹ : W)) :
    C.laplaceWeight f (C.indexOfSlot hc w) s = C.laplaceWeight f (C.indexOfSlot hc v) s := by
  have ht : blockHeightParameter (C.targetMatrix (C.indexOfSlot hc w)) s =
      blockHeightParameter (C.targetMatrix (C.indexOfSlot hc v)) s := by
    funext m
    unfold blockHeightParameter
    rw [← Equiv.sum_comp w⁻¹ (fun k => s k * (C.targetMatrix (C.indexOfSlot hc w) k m : ℂ)),
      ← Equiv.sum_comp v⁻¹ (fun k => s k * (C.targetMatrix (C.indexOfSlot hc v) k m : ℂ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : C.weylSlot hc (C.indexOfSlot hc w) (w⁻¹ k) =
        C.weylSlot hc (C.indexOfSlot hc v) (v⁻¹ k) := by
      rw [C.weylSlot_indexOfSlot hc hw, C.weylSlot_indexOfSlot hc hv]
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hk : s (w⁻¹ k) = s (v⁻¹ k) := congrFun he k
    rw [hk, C.targetMatrix_eq_of_slot hc _ _ _ _ h]
  rw [laplaceWeight, laplaceWeight, ht]

/-- Product of the two Laplace factors and the translation character. -/
def slotWeight (f : Y → ℂ) (y z : Y) (w : W) (s : Z) : ℂ :=
  C.laplaceWeight f (C.indexOfSlot hc w) s * weylHeightTest w⁻¹ y z s

theorem differentiable_slotWeight {f : Y → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (y z : Y) (w : W) :
    Differentiable ℂ (C.slotWeight hc f y z w) :=
  (C.differentiable_laplaceWeight hf hs _).mul (weylHeightTest_differentiable _ y z)

theorem slotWeight_swap (f : Y → ℂ) (y z : Y) {w : W} (hw : w ∈ C.weylSlots hc)
    {i j : Fin b} (hij : d i = d j) {s : Z} (hs : s i = s j) :
    C.slotWeight hc f y z (w * Equiv.swap i j) s = C.slotWeight hc f y z w s := by
  have he : s ∘ ((w * Equiv.swap i j)⁻¹ : W) = s ∘ (w⁻¹ : W) := by
    funext k
    rw [Function.comp_apply, Function.comp_apply, mul_inv_rev, Equiv.swap_inv,
      Equiv.Perm.mul_apply]
    by_cases hi : w⁻¹ k = i
    · rw [hi, Equiv.swap_apply_left, hs]
    by_cases hj : w⁻¹ k = j
    · rw [hj, Equiv.swap_apply_right, hs]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  unfold slotWeight weylHeightTest
  rw [C.laplaceWeight_eq_of_slot hc (C.swap_mem_weylSlots hc hw hij) hw f he, he]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
