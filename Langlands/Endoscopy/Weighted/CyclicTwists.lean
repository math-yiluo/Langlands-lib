import Langlands.Endoscopy.Weighted.TwistedActionPresentation
import Mathlib.Algebra.Group.Action.Pi

/-! # Twisted points on a Frobenius cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CyclicTwists
open _root_.CategoryTheory Langlands.Ngo.Counting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {P M : Type*} [Group P] [MulAction P M] (n : ℕ)

/-- Shift the factors, applying the return map only across the last edge. -/
def shift {X : Type*} (v : X ≃ X) : (Fin (n+1) → X) ≃ (Fin (n+1) → X) where
  toFun x := Fin.cases (v (x (Fin.last n))) (fun i => x i.castSucc)
  invFun x := Fin.lastCases (v.symm (x 0)) (fun i => x i.succ)
  left_inv x := by
    funext i
    cases i using Fin.lastCases <;> simp
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp

variable (σ : P ≃* P) (τ : M ≃ M)

def groupShift : (Fin (n+1) → P) ≃* (Fin (n+1) → P) where
  toEquiv := shift n σ.toEquiv
  map_mul' x y := by
    funext i
    cases i using Fin.cases <;> simp [shift]

variable (h : ∀ g m, τ (g • m) = σ g • τ m)

include h in
theorem compatible (g : Fin (n+1) → P) (x : Fin (n+1) → M) :
    shift n τ (g • x) = groupShift n σ g • shift n τ x := by
  funext i
  cases i using Fin.cases <;> simp [shift,groupShift,h]

/-- Change all frames by the same element. -/
def diagonal : P →* (Fin (n+1) → P) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Put the twist at the first factor, using identity arrows on the other edges. -/
def embed (x : TwistedPoint σ τ h) : TwistedPoint (groupShift n σ) (shift n τ) (compatible n σ τ h) where
  point _ := x.point
  twist := Fin.cases x.twist (fun _ => 1)
  fixed := by
    funext i
    cases i using Fin.cases <;> simp [shift,x.fixed]

private theorem act (g : P) (x : TwistedPoint σ τ h) :
    embed n σ τ h (g • x) = diagonal n g • embed n σ τ h x := by
  refine TwistedPoint.ext rfl ?_
  change Fin.cases (g * x.twist * (σ g)⁻¹) (fun _ => (1 : P)) =
    diagonal n g * (embed n σ τ h x).twist * (groupShift n σ (diagonal n g))⁻¹
  funext i
  cases i using Fin.cases <;> simp [embed,shift,groupShift,diagonal]

variable {n}

private def frames (p : Fin (n+1) → P) : Fin (n+1) → P :=
  Fin.induction (motive := fun _ => P) 1 (fun i g => p i.succ * g)

private theorem frames_zero (p : Fin (n+1) → P) : frames p 0 = 1 :=
  Fin.induction_zero _ _

private theorem frames_succ (p : Fin (n+1) → P) (i : Fin n) :
    frames p i.succ = p i.succ * frames p i.castSucc := Fin.induction_succ _ _ i

variable (n)

private theorem cover (y : TwistedPoint (groupShift n σ) (shift n τ) (compatible n σ τ h)) :
    ∃ (x : TwistedPoint σ τ h) (g : Fin (n+1) → P), g • embed n σ τ h x = y := by
  let g := frames y.twist
  have hg0 : g 0 = 1 := frames_zero _
  have hgs (i : Fin n) : g i.succ = y.twist i.succ * g i.castSucc := frames_succ _ i
  have hx (i : Fin (n+1)) : g i • y.point 0 = y.point i := by
    induction i using Fin.induction with
    | zero => rw [hg0,one_smul]
    | succ i ih =>
      rw [hgs,mul_smul,ih]
      simpa only [shift,Equiv.coe_fn_mk,Pi.smul_apply',Fin.cases_succ] using congrFun y.fixed i.succ
  let p := y.twist 0 * σ (g (Fin.last n))
  have hp : p • τ (y.point 0) = y.point 0 := by
    unfold p
    rw [mul_smul, ← h, hx]
    simpa only [shift,Equiv.coe_fn_mk,Pi.smul_apply',Fin.cases_zero] using congrFun y.fixed 0
  let x : TwistedPoint σ τ h := ⟨y.point 0,p,hp⟩
  refine ⟨x,g,TwistedPoint.ext (funext hx) ?_⟩
  change g * (embed n σ τ h x).twist * (groupShift n σ g)⁻¹ = y.twist
  funext i
  cases i using Fin.cases with
  | zero => simp [embed,groupShift,shift,x,p,hg0]
  | succ i => simp [embed,groupShift,shift,hgs]

private theorem constant (x y : TwistedPoint σ τ h) (g : Fin (n+1) → P)
    (hg : g • embed n σ τ h x = embed n σ τ h y) : diagonal n (g 0) = g := by
  have ht : g * (embed n σ τ h x).twist * (groupShift n σ g)⁻¹ = (embed n σ τ h y).twist :=
    congrArg TwistedPoint.twist hg
  funext i
  change g 0 = g i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he := congrFun ht i.succ
    simp [embed,groupShift,shift] at he
    exact ih.trans (mul_inv_eq_one.mp he).symm

/-- Ordinary return-map twists present the twists on the entire cycle. -/
theorem presentation : ActionPresentation (diagonal (P := P) n) (embed n σ τ h) where
  act := act n σ τ h
  cover := cover n σ τ h
  lift x y g hg := by
    have hd := constant n σ τ h x y g hg
    have hh : embed n σ τ h (g 0 • x) = embed n σ τ h y := by rw [act, hd, hg]
    have ha : g 0 • x = y := by
      refine TwistedPoint.ext (congrFun (congrArg TwistedPoint.point hh) 0) ?_
      simpa only [embed,Fin.cases_zero] using congrFun (congrArg TwistedPoint.twist hh) 0
    refine ⟨g 0,⟨hd,ha⟩,?_⟩
    exact fun a h' => congrFun h'.1 0

/-- A cycle of geometric factors contributes the groupoid for one return map. -/
def equivalence : TwistedGroupoid σ τ h ≌
    TwistedGroupoid (groupShift n σ) (shift n τ) (compatible n σ τ h) :=
  (presentation n σ τ h).equivalence

theorem equivalence_obj (x : TwistedGroupoid σ τ h) :
    ((equivalence n σ τ h).functor.obj x).back = embed n σ τ h x.back := rfl

theorem equivalence_map {x y : TwistedGroupoid σ τ h} (f : x ⟶ y) :
    ((equivalence n σ τ h).functor.map f).hom = diagonal n f.hom := rfl

end Langlands.Endoscopy.Weighted.CyclicTwists
