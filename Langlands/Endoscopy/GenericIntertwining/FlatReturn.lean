import Langlands.Endoscopy.GenericIntertwining.StandardComposition

/-! # Central corrections and compact restrictions under Weyl transport -/

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.LiftProduct

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open scoped NNReal ENNReal

universe u v v'

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} (p : LiftProduct a b w)
    {P U Q N : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (h' : IsSemidirectDecomposition Q E.M N) (hN : IsClosed (N : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hu : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (hQ : ∀ x : G, x ∈ Q ↔ b.rep * x * b.rep⁻¹ ∈ F.P)
    (hn : ∀ x : G, x ∈ N ↔ b.rep * x * b.rep⁻¹ ∈ F.N)

variable (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus N hN)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)
    (c : ℝ≥0)

/-- The target change of model including the scale and the action of the
central discrepancy. It is defined independently of the standard operator. -/
def returnTarget :
    ((DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A).representation.IntertwiningMap
      (F.ind (w.act π)) :=
  (returnConjugator h' hN hQ hn).targetMap (p.returnProduct h' hN hQ hn) π |>.comp
    (((c : ℝ) : ℂ) • ((Parabolic.mk Q E.M N h' hN).map e.symm).comp
      (normalizedInductionLeviEquiv h' hN δ' A).symm.toIntertwiningMap)

theorem returnTarget_eval (f : (DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A)
    (g : G) :
    F.eval (w.act π) (p.returnTarget h' hN hQ hn δ' e c f) g =
      p.correction π (((c : ℝ) : ℂ) • e.symm (Induction.eval Q
        (leviInflatedInducingRepresentation h' hN A) f (b.rep⁻¹ * g))) := rfl

/-- Translate the source, apply the operator, and return to the original target. -/
theorem returnStandard_apply
    (J : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A).representation)
    (f : D.sections π) :
    p.returnStandard (π := π) (A := A) h hU h' hN hP hu hQ hn δ δ' e J c f =
      p.returnTarget (π := π) (A := A) h' hN hQ hn δ' e c
        (J (a.standardSource (π := π) (A := A) h hU hP hu δ e f)) := rfl

variable {K : Subgroup G}

omit [LocallyCompactSpace G] in
/-- Compact representatives give a compact discrepancy at the intermediate Levi. -/
theorem levi_discrepancy_mem (ha : a.rep ∈ K) (hb : b.rep ∈ K) (hw : w.rep ∈ K) :
    (a.levi p.z⁻¹ : G) ∈ K := by
  have hz : (p.z : G) ∈ K := by
    rw [p.rep] at hw
    exact (K.mul_mem_cancel_left (K.mul_mem hb ha)).mp hw
  exact K.mul_mem (K.mul_mem ha (K.inv_mem hz)) (K.inv_mem ha)

/-- The central correction is constant when the transported actions agree
on compact Levi elements through a fixed linear identification. -/
theorem correction_eq (ha : a.rep ∈ K) (hb : b.rep ∈ K) (hw : w.rep ∈ K)
    {π' : Representation ℂ D.M V} {W : Type v'} [AddCommGroup W] [Module ℂ W]
    {B B' : Representation ℂ E.M W} (ε : (a.act π).Equiv B) (ε' : (a.act π').Equiv B')
    (he : ε.toLinearEquiv = ε'.toLinearEquiv)
    (hB : ∀ m : E.M, (m : G) ∈ K → B m = B' m) (v : V) :
    p.correction π v = p.correction π' v := by
  let m := a.levi p.z⁻¹
  have hm : B m = B' m := hB m (p.levi_discrepancy_mem ha hb hw)
  have he₀ : ε.toLinearEquiv ((a.act π) m v) = B m (ε.toLinearEquiv v) :=
    LinearMap.congr_fun (ε.isIntertwining' m) v
  rw [he, hm] at he₀
  have eq : (a.act π) m v = (a.act π') m v :=
    ε'.toLinearEquiv.injective (he₀.trans (LinearMap.congr_fun (ε'.isIntertwining' m) v).symm)
  change π (a.levi.symm (a.levi p.z⁻¹)) v = π' (a.levi.symm (a.levi p.z⁻¹)) v at eq
  rw [a.levi.symm_apply_apply] at eq
  change (D.half.toMonoidHom p.discrepancy⁻¹ : ℂ) • π (D.split.projection p.discrepancy⁻¹) v =
    (D.half.toMonoidHom p.discrepancy⁻¹ : ℂ) • π' (D.split.projection p.discrepancy⁻¹) v
  have hz : D.split.projection p.discrepancy = p.z := D.split.projection_levi p.z
  rw [map_inv D.split.projection, hz, eq]

variable {π' : Representation ℂ D.M V}
    {α β : E.M →* ℂˣ} {hα : IsOpen (α.ker : Set E.M)} {hβ : IsOpen (β.ker : Set E.M)}
    (ε : (a.act π).Equiv (A.twist α hα).representation)
    (ε' : (a.act π').Equiv (A.twist β hβ).representation)
    (he : ε.toLinearEquiv = ε'.toLinearEquiv)

include he in
/-- Left translation and a fixed inducing-space identification preserve
agreement of source restrictions at two twists. -/
theorem standardSource_eq_on (ha : a.rep ∈ K) (f : D.sections π) (g : D.sections π')
    (hf : ∀ k ∈ K, D.eval π f k = D.eval π' g k) (k : G) (hk : k ∈ K) :
    Induction.eval _ _ (a.standardSource (π := π) (A := A.twist α hα) h hU hP hu δ ε f) k =
    Induction.eval _ _ (a.standardSource (π := π') (A := A.twist β hβ) h hU hP hu δ ε' g) k := by
  change ε.toLinearEquiv (D.eval π f (a.rep⁻¹ * k)) = ε'.toLinearEquiv (D.eval π' g (a.rep⁻¹ * k))
  rw [he, hf _ (K.mul_mem (K.inv_mem ha) hk)]

include he in
/-- The full target change preserves agreement on the compact subgroup
when both twisting characters agree there. -/
theorem returnTarget_eq_on (ha : a.rep ∈ K) (hb : b.rep ∈ K) (hw : w.rep ∈ K)
    (hχ : ∀ m : E.M, (m : G) ∈ K → α m = β m)
    (f : (DynamicNormalization.leviTwistedInductionFunctor h' hN).obj (A.twist α hα))
    (g : (DynamicNormalization.leviTwistedInductionFunctor h' hN).obj (A.twist β hβ))
    (hf : ∀ k ∈ K, Induction.eval _ _ f k = Induction.eval _ _ g k) (k : G) (hk : k ∈ K) :
    F.eval (w.act π) (p.returnTarget (π := π) (A := A.twist α hα) h' hN hQ hn δ' ε c f) k =
    F.eval (w.act π') (p.returnTarget (π := π') (A := A.twist β hβ) h' hN hQ hn δ' ε' c g) k := by
  have hB (m : E.M) (hm : (m : G) ∈ K) :
      (A.twist α hα).representation m = (A.twist β hβ).representation m := by
    change (α m : ℂ) • A.representation m = (β m : ℂ) • A.representation m
    rw [hχ m hm]
  change p.correction π (((c : ℝ) : ℂ) • ε.toLinearEquiv.symm (Induction.eval _ _ f (b.rep⁻¹ * k))) =
    p.correction π' (((c : ℝ) : ℂ) • ε'.toLinearEquiv.symm (Induction.eval _ _ g (b.rep⁻¹ * k)))
  rw [p.correction_eq ha hb hw ε ε' he hB, he]
  exact congrArg (fun x : A => p.correction π' (((c : ℝ) : ℂ) • ε'.toLinearEquiv.symm x))
    (hf _ (K.mul_mem (K.inv_mem hb) hk))

end Langlands.Endoscopy.GenericIntertwining.LiftProduct
