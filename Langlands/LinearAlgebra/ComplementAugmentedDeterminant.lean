import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic

/-! # The determinant of a linear map augmented by kernel coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
  [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

private theorem abs_det_of_involutive {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Module.Finite ℝ X] (L : Module.End ℝ X) (h : L.comp L = LinearMap.id) :
    |L.det| = 1 := by
  have hd := congrArg (fun A : Module.End ℝ X => A.det) h
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hab := (abs_eq_iff_mul_self_eq (a := L.det) (b := (1 : ℝ))).mpr (by simpa using hd)
  simpa using hab

/-- In the augmented map, the auxiliary input fills the kernel of `D`,
and `B` reads the corresponding coordinates. Its absolute determinant is
the transverse determinant of `D` with the identity on the kernel. -/
def ComplementAugmentedDeterminantStatement
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] : Prop :=
  ∀ (D : Module.End ℝ E) (h : IsCompl D.ker D.range) (e : V ≃ₗ[ℝ] D.ker)
    (B : E →ₗ[ℝ] V),
    let T := D.ker.subtype.comp e.toLinearMap
    (∀ v, B (T v) = v) →
    let P := D.ker.projection D.range h
    let fst := LinearMap.fst ℝ E V
    let snd := LinearMap.snd ℝ E V
    let L := (D.comp fst + T.comp snd).prod (B.comp fst)
    |L.det| = |(P - D).det|

theorem complementAugmentedDeterminant : ComplementAugmentedDeterminantStatement
    (E := E) (V := V) := by
  intro D h e B T hB
  let P := D.ker.projection D.range h
  let fst := LinearMap.fst ℝ E V
  let snd := LinearMap.snd ℝ E V
  let L := (D.comp fst + T.comp snd).prod (B.comp fst)
  change |L.det| = |(P - D).det|
  have hP (x : E) : P x ∈ D.ker := Submodule.projection_apply_mem h x
  have hPP (x : E) : P (P x) = P x := Submodule.projection_apply_of_mem_left h (hP x)
  have hPT (v : V) : P (T v) = T v := Submodule.projection_apply_of_mem_left h (e v).property
  have hDP (x : E) : D (P x) = 0 := LinearMap.mem_ker.mp (hP x)
  have hDT (v : V) : D (T v) = 0 := LinearMap.mem_ker.mp (e v).property
  have hTB (x : E) : T (B (P x)) = P x := by
    obtain ⟨v, hv⟩ := e.surjective ⟨P x, hP x⟩
    have hv' : T v = P x := congrArg Subtype.val hv
    rw [← hv', hB]
  let W := (fst - P.comp fst + T.comp snd).prod (B.comp (P.comp fst))
  have hW (p : E × V) : W p = (p.1 - P p.1 + T p.2, B (P p.1)) := rfl
  have hW2 : W.comp W = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change W (W p) = p
    rw [hW, hW]
    simp only [map_add, map_sub, hPP, hPT, sub_self, zero_add, hB, hTB,
      add_sub_cancel_right, sub_add_cancel, Prod.mk.eta]
  let S := fst.prod (snd + B.comp (fst - P.comp fst))
  let J := fst.prod (-snd)
  have hS (p : E × V) : S p = (p.1, p.2 + B (p.1 - P p.1)) := rfl
  have hJ (p : E × V) : J p = (p.1, -p.2) := rfl
  have hJ2 : J.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change J (J p) = p
    simp [hJ]
  have hSJ2 : (S.comp J).comp (S.comp J) = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change S (J (S (J p))) = p
    rw [hS, hJ, hS, hJ]
    exact Prod.ext rfl (by dsimp only; abel)
  have hSdet : |S.det| = 1 := by
    have hdet := abs_det_of_involutive (S.comp J) hSJ2
    rw [LinearMap.det_comp, abs_mul, abs_det_of_involutive J hJ2, mul_one] at hdet
    exact hdet
  let R := ((P + P - LinearMap.id : Module.End ℝ E).comp fst).prod snd
  have hR (p : E × V) : R p = (P p.1 + P p.1 - p.1, p.2) := rfl
  have hR2 : R.comp R = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change R (R p) = p
    rw [hR, hR]
    exact Prod.ext (by dsimp only; simp only [map_add, map_sub, hPP]; abel) rfl
  let Q := (P - D).prodMap (LinearMap.id : Module.End ℝ V)
  have hQ (p : E × V) : Q p = (P p.1 - D p.1, p.2) := rfl
  have hL : L = Q.comp (R.comp (S.comp W)) := by
    apply LinearMap.ext
    intro p
    change (D p.1 + T p.2, B p.1) = Q (R (S (W p)))
    rw [hQ, hR, hS, hW]
    apply Prod.ext
    · dsimp only
      simp only [map_add, map_sub, hPP, hPT, hDP, hDT, sub_self, zero_add, add_zero, sub_zero]
      abel
    · dsimp only
      simp only [map_add, map_sub, hPP, hPT, sub_self, zero_add, add_sub_cancel_right]
      abel
  rw [hL, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, abs_mul,
    abs_det_of_involutive W hW2, hSdet, abs_det_of_involutive R hR2, mul_one, mul_one, mul_one]
  change |((P - D).prodMap (LinearMap.id : Module.End ℝ V)).det| = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

end Langlands
