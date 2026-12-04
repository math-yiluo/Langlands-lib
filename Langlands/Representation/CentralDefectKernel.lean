import Langlands.Representation.ScalarSubReduction
import Langlands.Representation.Smooth.Schur.Proof
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # The central defect of a short extension -/

noncomputable section

namespace Langlands.ScalarSubReduction

universe uG uV uW

variable {H : Type uG} [Group H]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A : Representation ℂ H V} {B : Representation ℂ H W}

private theorem map_centralDefect_eq_zero (q : A.IntertwiningMap B)
    (z : Subgroup.center H) (c : ℂ) (hc : ∀ w, B z w = c • w) (v : V) :
    q (centralDefect A z c v) = 0 := by
  rw [centralDefect_apply, map_sub, map_smul,
    Representation.IntertwiningMap.isIntertwining _ _ q, hc, sub_self]

/-- The central defect takes values in the kernel of any map to a representation
on which the central element has the prescribed scalar action. -/
def centralDefectToKernel (q : A.IntertwiningMap B)
    (z : Subgroup.center H) (c : ℂ) (hc : ∀ w, B z w = c • w) :
    A.IntertwiningMap q.ker.toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.codRestrict q.ker.toSubmodule (centralDefect A z c).toLinearMap
      (fun v => map_centralDefect_eq_zero q z c hc v)) (fun g v => by
    apply Subtype.ext
    exact (centralDefect A z c).isIntertwining _ _ g v)

@[simp]
theorem centralDefectToKernel_apply_coe (q : A.IntertwiningMap B)
    (z : Subgroup.center H) (c : ℂ) (hc : ∀ w, B z w = c • w) (v : V) :
    (centralDefectToKernel q z c hc v : V) = A z v - c • v := rfl

/-- If the short extension has irreducible kernel and the central defect is
nonzero, every map to the admissible irreducible quotient is scalar times the
quotient map. -/
theorem rank_intertwiningMap_le_one_of_centralDefect [TopologicalSpace H]
    (q : A.IntertwiningMap B) (hq : Function.Surjective q)
    (hK : q.ker.toRepresentation.IsIrreducible)
    (haB : IsAdmissible B) (hiB : B.IsIrreducible)
    (z : Subgroup.center H) (c : ℂ) (hc : ∀ w, B z w = c • w)
    (hdefect : ∃ v, A z v ≠ c • v) : Module.rank ℂ (A.IntertwiningMap B) ≤ 1 := by
  let d := centralDefectToKernel q z c hc
  have hd : d ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ := hdefect
    apply hv
    apply sub_eq_zero.mp
    change (d v : V) = 0
    rw [hzero]
    rfl
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero d).resolve_right hd
  apply (rank_le_one_iff (K := ℂ) (V := A.IntertwiningMap B)).mpr
  refine ⟨q, fun f => ?_⟩
  have hfker : q.toLinearMap.ker ≤ f.toLinearMap.ker := by
    intro v hv
    obtain ⟨x, hx⟩ := hsurj (⟨v, hv⟩ : q.ker.toSubmodule)
    change f v = 0
    have he : centralDefect A z c x = v := congrArg Subtype.val hx
    rw [← he]
    exact map_centralDefect_eq_zero f z c hc x
  let L := (q.toLinearMap.liftOfSurjective hq) ⟨f.toLinearMap, hfker⟩
  have hL (v : V) : L (q v) = f v :=
    LinearMap.equivOfSurjective_apply hq hfker
  let E : B.IntertwiningMap B :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L (fun g w => by
      obtain ⟨v, rfl⟩ := hq w
      rw [← q.isIntertwining, hL, hL, f.isIntertwining])
  obtain ⟨a, hc, _⟩ := admissibleSchur_scalarEndomorphism B haB hiB E
  refine ⟨a, ?_⟩
  ext v
  exact (congrArg (fun T : B.IntertwiningMap B => T (q v)) hc).symm.trans (hL v)

end Langlands.ScalarSubReduction
