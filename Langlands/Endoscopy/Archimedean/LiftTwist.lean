import Langlands.Endoscopy.Archimedean.NormalizerLift
import Langlands.Endoscopy.Archimedean.OmegaRepresentation

/-! # Twisting unitary lifts and their inducing representations -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {B : TwistedSpace G X} {ω ω' : G →* ℂ} {n : ℕ}

/-- Purely imaginary parameters in the complexified dual. -/
def PW.imaginary (n : ℕ) : AddSubgroup (PW.Parameter n) where
  carrier := {z | ∀ i, (z i).re = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    simp [ha i, hb i]
  neg_mem' := by
    intro a ha i
    simp [ha i]

namespace Height

theorem exponential_norm (z : PW.imaginary n) {a : PW.Parameter n} (ha : PW.realPart a = a) :
    ‖exponential z a‖ = 1 := by
  rw [exponential, Complex.norm_exp, Complex.re_sum]
  suffices h : ∀ i : Fin n, ((z.val i) * a i).re = 0 by simp [h]
  intro i
  have hai : (a i).im = 0 := by
    have h := congrArg (fun b : PW.Parameter n => (b i).im) ha
    simpa [PW.realPart] using h.symm
  simp [Complex.mul_re, z.property i, hai]

theorem twist_norm (H : Height B n) (ω : G →* ℂ) (z : PW.imaginary n) (γ : X) :
    ‖(H.twist ω z).factor γ‖ = 1 := exponential_norm z (H.real_space γ)

end Height

namespace Multiplier

variable (C : Multiplier B ω ω')

theorem char_ne_zero (g : G) : C.char g ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit g).map C.char)

theorem char_ad (γ : X) (g : G) : C.char (B.ad γ g) * ω g = ω' g * C.char g := by
  have h : B.left (B.ad γ g) γ = B.right γ g := (B.chart γ).apply_symm_apply _
  apply mul_right_cancel₀ (C.nonzero γ)
  calc
    _ = (C.char (B.ad γ g) * C.factor γ) * ω g := by ring
    _ = _ := by rw [← C.left, h, C.right]; ring

end Multiplier

namespace NormalizerLift

variable (p : NormalizerLift.{u,v,w} B ω) (C : Multiplier B ω ω')
    (hc : ∀ γ, ‖C.factor γ‖ = 1)

/-- Restrict the modifying character to the inducing subgroup. -/
abbrev modifyRep : HilbertRepresentation.{u,w} p.levi where
  Space := p.rep.Space
  action :=
    { toFun := fun a => C.char a • p.rep.action a
      map_one' := by simp
      map_mul' := by intro a b; simp only [Subgroup.coe_mul, map_mul, smul_mul_smul_comm] }
  continuous_action := by
    change Continuous fun t : p.levi × p.rep.Space => C.char t.1 • p.rep.action t.1 t.2
    exact (C.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      p.rep.continuous_action

/-- Modify the operator and the inducing representation at once. -/
def modify : NormalizerLift.{u,v,w} B ω' where
  levi := p.levi
  rep := p.modifyRep C
  point := p.point
  normalizes := p.normalizes
  op := p.op.trans (rotation ⟨C.factor p.point, mem_sphere_zero_iff_norm.mpr (hc p.point)⟩)
  intertwines g h e x := by
    change C.char h • p.rep.action h (C.factor p.point • p.op x) =
      ω' g • C.factor p.point • p.op (C.char g • p.rep.action g x)
    have hχ := C.char_ad p.point g
    rw [e] at hχ
    rw [map_smul, p.intertwines _ _ e, map_smul, smul_comm (C.factor p.point) (ω _),
      ← mul_smul, hχ, mul_smul, smul_comm (C.char g) (C.factor p.point)]

/-- The imaginary twists on lifted pairs of Waldspurger §2.8. -/
def twist (H : Height B n) (z : PW.imaginary n) : NormalizerLift.{u,v,w} B ω :=
  p.modify (H.twist ω z) (H.twist_norm ω z)

/-- The additive action laws, at the level of conjugacy classes. -/
def TwistLaws (H : Height B n) : Prop :=
  (p.twist H 0).Conjugate p ∧
  ∀ z t : PW.imaginary n, ((p.twist H z).twist H t).Conjugate (p.twist H (z + t))

end NormalizerLift

/-- Scalar modification with unitary factor respects phase and preserves and
reflects conjugacy and essentiality. Imaginary twists act additively on classes. -/
def LiftTwistStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    (B : TwistedSpace G X) (ω ω' : G →* ℂ) (p q : NormalizerLift.{u,v,w} B ω)
    (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1),
    ((p.modify C hc).Conjugate (q.modify C hc) ↔ p.Conjugate q) ∧
    (∀ z : Circle, (p.phase z).modify C hc = (p.modify C hc).phase z) ∧
    ((p.modify C hc).Essential ↔ p.Essential) ∧
    ∀ (n : ℕ) (H : Height B n), p.TwistLaws H

end Langlands.Endoscopy.Archimedean
