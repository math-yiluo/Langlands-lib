import Langlands.Endoscopy.CoTempered.FlagPreimage

/-! # The chamber coordinates from the two actual inducing modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General Aubert.General.GroupTransport

universe g r m
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

namespace ChamberCoordinates
variable {D E Q : Parabolic G}

def reindex (h : D = Q) (π : SmoothRep.{0,g,r} ℂ D.M) : SmoothRep.{0,g,r} ℂ Q.M :=
  SmoothRep.of (π.representation.comp (Subgroup.inclusion (congrArg Parabolic.M h).ge))
    (isSmooth_comp _ (continuous_subtype_val.subtype_mk _) π.isSmooth)

variable {V : Type r} [AddCommGroup V] [Module ℂ V]
  {W : Type m} [AddCommGroup W] [Module ℂ W]

def sectionEquiv (h : D = Q) {π : Representation ℂ D.M V} {σ : Representation ℂ Q.M W}
    (e : V ≃ₗ[ℂ] W)
    (he : ∀ x v, e (π x v) = σ (Subgroup.inclusion (congrArg Parabolic.M h).le x) (e v)) :
    (D.ind π).Equiv (Q.ind σ) := by
  subst Q
  let i : π.Equiv σ := Representation.Equiv.mk e (fun x => LinearMap.ext (he x))
  exact Induction.smoothInducedEquiv D.P
    (twistEquiv D.half.toMonoidHom (Representation.Equiv.mk i.toLinearEquiv
      (fun p => i.isIntertwining' (D.split.projection p))))

theorem sectionEquiv_apply (h : D = Q) {π : Representation ℂ D.M V} {σ : Representation ℂ Q.M W}
    (e : V ≃ₗ[ℂ] W)
    (he : ∀ x v, e (π x v) = σ (Subgroup.inclusion (congrArg Parabolic.M h).le x) (e v))
    (f : D.sections π) (x : G) :
    (sectionEquiv h (π := π) (σ := σ) e he f).1.1 x = e (f.1.1 x) := by
  subst Q
  rfl

variable (hD : D = Q) (π : SmoothRep.{0,g,r} ℂ D.M)

def original : (D.ind π.representation).Equiv (Q.ind (reindex hD π).representation) :=
  sectionEquiv hD (LinearEquiv.refl ℂ π) (fun _ _ => rfl)

theorem original_apply (f : D.sections π.representation) (x : G) :
    (original hD π f).1.1 x = f.1.1 x := by
  subst Q
  rfl

variable (hE : E = Q) (w : Lift D E) (u : Lift Q Q) (hw : w.rep = u.rep)
  {σ : Representation ℂ E.M W} (i : (w.act π.representation).Equiv σ)

omit [LocallyCompactSpace G] in
include hw in
private theorem inverse_action (x : E.M) (v : W) :
    i.symm (σ x v) = u.act (reindex hD π).representation
      (Subgroup.inclusion (congrArg Parabolic.M hE).le x) (i.symm v) := by
  subst D
  subst E
  have hl : w = u := by
    cases w
    cases u
    dsimp only at hw
    subst_vars
    rfl
  subst w
  exact LinearMap.congr_fun (i.symm.isIntertwining' x) v

def translated (hw : w.rep = u.rep) :
    (E.ind σ).Equiv (Q.ind (u.act (reindex hD π).representation)) :=
  sectionEquiv hE i.symm.toLinearEquiv (inverse_action hD π hE w u hw i)

theorem translated_apply (f : E.sections σ) (x : G) :
    (translated hD π hE w u i hw f).1.1 x = i.symm (f.1.1 x) :=
  sectionEquiv_apply hE i.symm.toLinearEquiv (inverse_action hD π hE w u hw i) f x

end ChamberCoordinates

namespace Mixed.IntegralDiagram
open ChamberCoordinates
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {Y : IntegralDiagram.{g,r} b k K} {e : Fin k → ℝ} (J : Y.upper.Images e)
  {P L N : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O)
  (h : J.I.D = Reflection.outer O) (hl : Y.P₀.D = R.inner) (hr : Y.wP₀.D = R.inner)
  (hw : J.w.rep = R.w) (hg : Y.bottom.change.w.rep = R.w)
  (same : ∀ v, Y.bottom.change.identify 0 (J.left.value v) = J.right.value v)
  (s : ℂ)

private def unchanged :
    (J.w.act (J.I.twisted s).representation).Equiv ((J.I.translate J.w).twisted s).representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun _ => rfl)

/-- Use the actual twisted representations on the two source Levis.
On the lower target undo the inducing identification of the integral.
It suffices to compare the two embeddings at the origin. -/
def coordinates : ChamberCoordinates.{g,r,r,r} J.diagram R s where
  π := reindex h (J.I.twisted s)
  σ := reindex hl (Y.P₀.twisted (exponents b e s))
  source := original h (J.I.twisted s)
  target := translated h (J.I.twisted s) h J.w R.onOuter (unchanged J s) hw
  source₀ := original hl (Y.P₀.twisted (exponents b e s))
  target₀ := translated hl (Y.P₀.twisted (exponents b e s)) hr Y.bottom.change.w R.onInner
    (Y.bottom.change.identify (exponents b e s)) hg
  outer := LinearEquiv.refl ℂ _
  left := LinearMap.id
  right := (Y.bottom.change.identify (exponents b e s)).symm.toIntertwiningMap.toLinearMap
  source_eval f := original_apply h (J.I.twisted s) f 1
  target_eval f := translated_apply h (J.I.twisted s) h J.w R.onOuter hw (unchanged J s) f 1
  source₀_eval f := original_apply hl (Y.P₀.twisted (exponents b e s)) f 1
  target₀_eval f := translated_apply hl (Y.P₀.twisted (exponents b e s)) hr
    Y.bottom.change.w R.onInner hg (Y.bottom.change.identify (exponents b e s)) f 1
  same v := by
    let i := Y.bottom.change.identify (exponents b e s)
    change J.left.value v = i.symm (J.right.value v)
    have hv : i (J.left.value v) = J.right.value v :=
      (Y.bottom.change.fixed (exponents b e s) (J.left.value v)).trans (same v)
    rw [← hv, Representation.Equiv.symm_apply_apply]

theorem coordinates_identify (v : Y.P₀.A) :
    (coordinates J R h hl hr hw hg same s).right (Y.bottom.change.identify (exponents b e s) v) =
      (coordinates J R h hl hr hw hg same s).left v :=
  Representation.Equiv.symm_apply_apply (Y.bottom.change.identify (exponents b e s)) v

include hg in
theorem translatedLevi (hM : Y.P₀.D.M = R.fine.M) : Y.wP₀.D.M = R.fine.M := by
  ext x
  let y := R.w⁻¹ * x * R.w
  have hy := Y.bottom.change.w.carries y
  have he : R.w * y * R.w⁻¹ = x := by unfold y; group
  rw [hM,hg,he] at hy
  have hr' := R.refined y
  rw [he] at hr'
  exact hy.symm.trans hr'

open MeasureTheory
variable [T2Space G] [LocallyCompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (hM : J.I.D.M = L) (hN : J.I.D.N = N)
  (hL : Y.P₀.D.M = R.fine.M) (hu : Y.P₀.D.N = R.fine.N) (hv : Y.wP₀.D.N = R.fine.N)

/-- Test both standard integrals on the actual twisted source modules
without separate choices of the four section equivalences. -/
def simultaneous (hw : J.w.rep = R.w) (hg : Y.bottom.change.w.rep = R.w)
    (same : ∀ v, Y.bottom.change.identify 0 (J.left.value v) = J.right.value v)
    (hc : R.CompactProjection K)
    (hM : J.I.D.M = L) (hN : J.I.D.N = N)
    (hL : Y.P₀.D.M = R.fine.M) (hu : Y.P₀.D.N = R.fine.N) (hv : Y.wP₀.D.N = R.fine.N)
    {α β : ℂ}
    (A : StandardIntegral J.w (J.I.twisted s))
    (ha : A.OrbitMass K (R.mass K μ))
    (hz : Y.P₀.χ (exponents b e s) ∈ Y.bottom.Ω)
    (hb : (Y.bottom.J ⟨_,hz⟩).OrbitMass K (R.mass K μ))
    (hα : ∀ f, (J.maximal s f).1.1 1 = α • (A.weyl f).1.1 1)
    (hβ : Y.bottom.scalar ⟨_,hz⟩ = β) :
    Convergence (Y := Y) (J := J) (coordinates J R
      (parabolic_eq hM hN) (parabolic_eq hL hu)
      (parabolic_eq (translatedLevi R hg hL) hv) hw hg same s) μ α β := by
  have hm := R.test_mass K μ J.I.compact
  have hn := R.mass_ne_zero K μ J.I.compact
  exact Convergence.ofVolumes _ μ hM hN hL hu hv hw hg A hz hn hn ha hb
    ((congrArg μ (R.maximal_preimage K hw hN hN)).trans hm)
    ((congrArg μ (R.refined_preimage K hg hu hv hc)).trans hm)
    (coordinates_identify J R _ _ _ hw hg same s) hα hβ

end Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram
