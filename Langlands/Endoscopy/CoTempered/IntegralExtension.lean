import Langlands.Endoscopy.CoTempered.IntegralMark
import Langlands.Endoscopy.CoTempered.PacketImages

/-! # Inducing extensions for the two reordering integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Mixed.UpperSeries
open scoped TensorProduct

universe u g r v t a l i o w j
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {D E : Parabolic G} {π : SmoothRep.{0,g,r} ℂ D.M}

namespace Series
variable (A : Series.{g,r,0} ℂ K) (w : Lift A.D A.D)
  (X : (w.act (A.family 0)).Equiv (A.family 0)) (h : A.D = D)
  (L : (A.atParabolic h).representation.Equiv π.representation)
  {τ : Representation ℂ D.M π} (Φ : τ.Equiv π.representation)

/-- Use the two extensions to determine the right inducing coordinates
from those on the left. -/
def rightLevi : ((A.translate w).atParabolic h).representation.Equiv τ := by
  subst D
  exact (X.trans L).trans Φ.symm

theorem rightLevi_eval (smooth : IsSmooth τ) (f : ((A.translate w).induced 0).Sec) :
    D.eval _ ((A.atParabolicEquiv h (π := π) L) (A.identify w X f)) 1 =
      Φ (D.eval _ ((A.translate w).atParabolicEquiv h (π := SmoothRep.of τ smooth)
        (A.rightLevi w X h (π := π) L Φ) f) 1) := by
  subst D
  exact (Φ.toLinearEquiv.apply_symm_apply (L (X (f.1.1 1)))).symm

end Series

namespace Mixed.IntegralDiagram
variable {b : ℕ+} {k : ℕ} (Y : IntegralDiagram.{g,r} b k K)
  (e : Fin k → ℝ) {z : Lift D E} [MeasurableSpace z.domain] [BorelSpace z.domain]
  (J : MatchedReorder z π) (L : Y.reorder.Mark e J.left J.scalar)
  (X : (Y.w₂.act ((Y.P₂.onLine e).family 0)).Equiv ((Y.P₂.onLine e).family 0))

/-- The right-hand integral must have the same target parabolic, lift,
quotient measure and scalar as the marked comparison data. -/
structure Right where
  same : Y.wP₁.D = E
  rep : Y.reorder'.change.w.rep = z.rep
  mem : (Y.P₂.translate Y.w₂).χ (exponents b e 0) ∈ Y.reorder'.Ω
  [meas : MeasurableSpace Y.reorder'.change.w.domain]
  [borel : BorelSpace Y.reorder'.change.w.domain]
  vol : HEq (Y.reorder'.J ⟨(Y.P₂.translate Y.w₂).χ (exponents b e 0),mem⟩).measure J.right.measure
  scalar : Y.reorder'.scalar ⟨(Y.P₂.translate Y.w₂).χ (exponents b e 0),mem⟩ = J.scalar

variable (R : Y.Right e J)

def rightMark : Y.reorder'.Mark e J.right J.scalar where
  same := L.same
  same' := R.same
  rep := R.rep
  levi := (Y.P₂.onLine e).rightLevi Y.w₂ X L.same (π := π) L.levi J.Φ
  mem := R.mem
  meas := R.meas
  borel := R.borel
  vol := R.vol
  scalar := R.scalar

omit [BorelSpace z.domain] in
theorem two (f : (((Y.P₂.translate Y.w₂).onLine e).induced 0).Sec) :
    D.eval _ (L.source ((Y.P₂.onLine e).identify Y.w₂ X f)) 1 =
      J.Φ (D.eval _ ((Y.rightMark e J L X R).source f) 1) :=
  (Y.P₂.onLine e).rightLevi_eval Y.w₂ X L.same (π := π) L.levi J.Φ J.smooth f

end Mixed.IntegralDiagram

namespace Mixed.UpperSeries.TensorImage
variable [SecondCountableTopology G]
variable {P₁ P₀ P₁' P₀' I : Series.{g,r,0} ℂ K} {s : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {Y : Type l} [AddCommGroup Y] [Module ℂ Y]
  {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] Y} {e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y} {w : Lift I.D I.D}
  (C : TensorImage P₁ P₀ I s q p e) (C' : TensorImage P₁' P₀' (I.translate w) s q p e)
  (d : (C'.S.inside C'.A).representation.Equiv (C.S.inside C.A).representation)

/-- Compare two evaluations on the middle inductions by checking their
maps out of the inner spaces only on pure tensors. -/
theorem extension_eval (τ : V ≃ₗ[ℂ] V)
    (h : ∀ v t, C.domain (d (C'.domain.symm (v ⊗ₜ[ℂ] t))) = τ v ⊗ₜ[ℂ] t)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (Φ : W ≃ₗ[ℂ] W)
    (l r : V ⊗[ℂ] T →ₗ[ℂ] W)
    (pure : ∀ v t, l (τ v ⊗ₜ[ℂ] t) = Φ (r (v ⊗ₜ[ℂ] t))) (f : (P₁'.induced s).Sec) :
    l (C.slice 1 (C.middle C' d f)) = Φ (r (C'.slice 1 f)) := by
  have H : l.comp (TensorProduct.map τ.toLinearMap LinearMap.id) = Φ.toLinearMap.comp r := by
    apply TensorProduct.ext'
    intro v t
    rw [LinearMap.comp_apply, TensorProduct.map_tmul]
    exact pure v t
  rw [C.middle_map C' d τ h]
  exact LinearMap.congr_fun H _

end Mixed.UpperSeries.TensorImage
end

namespace PacketSeries.Columns
open Langlands.Endoscopy.Classification PairedExtension Parameter Aubert.General
variable {W : Type u} [Group W] [TopologicalSpace W]
  {K K' : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
  {C : PacketTable.{u,v,w,i,g,r,o} K'} {x : Key K} {y : Key K'}
  {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] [SecondCountableTopology G.X]
  {D : C.Transfers.{u,v,w,i,g,r,o,a}} {U : OpenSubgroup G.X}
  {M : Model B x G (D.gl y).glGroup (D.gl y).rep} {c : (B.packet x).Support}
  {I : Series.{g,r,0} ℂ U} {w₁ : Lift I.D I.D}
  {L₀ : LeviCoordinates (I.family 0) (I.modelLift w₁)
    (PairedExtension.levi B x (D.gl y).rep c) M.w}
  {S : Standard D y} {T : Type j} [AddCommGroup T] [Module ℂ T]
  {q₀ : T →ₗ[ℂ] (B.group x).model c.val}
  {b : ℕ+} {k : ℕ} {Y : IntegralDiagram.{g,r} b k U} {e : Fin k → ℝ}
  (H : Columns I w₁ L₀ S q₀ Y.upper e)
  (F : ∀ s, (I.induced s).act.IntertwiningMap ((I.translate w₁).induced s).act)
  {P E : Parabolic G.X} {z : Lift P E} {π : SmoothRep.{0,g,r} ℂ P.M}
  [MeasurableSpace z.domain] [BorelSpace z.domain]
  (J : MatchedReorder z π) (L : Y.reorder.Mark e J.left J.scalar)
  (X : (Y.w₂.act ((Y.P₂.onLine e).family 0)).Equiv ((Y.P₂.onLine e).family 0))
  (R : Y.Right e J)

/-- The two marked integrals satisfy all reordering tests if their target
coordinates agree with the inner tensor evaluations and the GL extension
on pure tensors. -/
def integralTests (Amax : ((I.translate w₁).induced 0).act.Equiv (I.induced 0).act)
    (closed : IsClosed (P.M : Set G.X))
    (l r : S.V ⊗[ℂ] T →ₗ[ℂ] π)
    (left : ∀ f, E.eval _ (L.dest f) 1 = l ((H.left.tensor 0).slice 1 f))
    (right : ∀ f, E.eval _ ((Y.rightMark e J L X R).dest f) 1 =
      r ((H.right.tensor 0).slice 1 f))
    (pure : ∀ v t, l (S.T.op v ⊗ₜ[ℂ] t) = J.Φ (r (v ⊗ₜ[ℂ] t))) :
    J.Tests ((H.images F).diagram.identify ((Y.P₂.onLine e).identify Y.w₂ X) Amax)
      L.source := by
  refine Y.tests (H.images F) _ J L (Y.rightMark e J L X R) closed (Y.two e J L X R) ?_
  intro f
  exact (left _).trans (((H.left.tensor 0).extension_eval (H.right.tensor 0)
    H.change S.T.op H.pure J.Φ.toLinearEquiv l r pure f).trans
      (congrArg J.Φ (right f).symm))

end PacketSeries.Columns
end Langlands.Endoscopy.CoTempered.MainDiagram
