import Langlands.Endoscopy.CoTempered.FlagRay
import Langlands.Endoscopy.CoTempered.FlagCommon
import Langlands.Endoscopy.CoTempered.IntegralMark

/-! # The reordering integrals on the reflection-fixed ray -/

noncomputable section
open Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed
universe g r
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B B' : Series.{g,r,0} (Parameters b k) K}

namespace StandardIntegral
variable {D E E' : Parabolic G} {w : Lift D E} {w' : Lift D E'}
  {π σ : SmoothRep.{0,g,r} ℂ D.M}

/-- Equality of the raw integrals after applying the inducing map on
values. This form allows two presentations of the target parabolic. -/
theorem value_natural [m : MeasurableSpace w.domain] [bm : BorelSpace w.domain]
    [m' : MeasurableSpace w'.domain] [bm' : BorelSpace w'.domain]
    (J : StandardIntegral w π) (I : StandardIntegral w' σ)
    (hE : E' = E) (hw : w'.rep = w.rep) (vol : HEq I.measure J.measure)
    (closed : IsClosed (D.M : Set G)) (φ : σ.representation.Equiv π.representation)
    (f : D.sections σ.representation) (x : G) :
    φ ((I.weyl f).1.1 x) = (J.weyl (D.map φ f)).1.1 x := by
  subst E'
  have he : w' = w := by cases w'; congr 1
  subst w'
  have hm : m' = m := bm'.measurable_eq.trans bm.measurable_eq.symm
  subst m'
  exact congrArg (fun v : E.sections (w.act π.representation) => v.1.1 x)
    (J.natural I (eq_of_heq vol) closed φ f)

end StandardIntegral

namespace Series
variable {w : Lift A.D A.D} {m : Parameters b k}

/-- Reflection invariance of the unramified twists along the whole ray. -/
def FixedRay (A : Series.{g,r,0} (Parameters b k) K) (w : Lift A.D A.D) (m : Parameters b k) :=
  ∀ z x, (A.χ (radial m z)).val (w.levi.symm x) = (A.χ (radial m z)).val x

/-- Use one linear map throughout the common twist. -/
def moveOnRay (h : A.FixedRay w m)
    (φ : (w.act (A.twisted m).representation).Equiv (A.twisted m).representation) (z : ℂ) :
    (w.act (A.twisted (radial m z)).representation).Equiv (A.twisted (radial m z)).representation := by
  refine Representation.Equiv.mk φ.toLinearEquiv (fun x => LinearMap.ext fun v => ?_)
  have hi : φ (((A.χ m).val (w.levi.symm x) : ℂ) • A.A.representation (w.levi.symm x) v) =
      ((A.χ m).val x : ℂ) • A.A.representation x (φ v) := LinearMap.congr_fun (φ.isIntertwining' x) v
  have he := h 1 x
  rw [radial_one] at he
  rw [he, map_smul] at hi
  have hv := smul_right_injective _ ((A.χ m).val x).ne_zero hi
  change φ (((A.χ (radial m z)).val (w.levi.symm x) : ℂ) • A.A.representation (w.levi.symm x) v) =
    ((A.χ (radial m z)).val x : ℂ) • A.A.representation x (φ v)
  rw [h z x, map_smul, hv]

namespace IntegralData
theorem initial_value (I : A.IntegralData B) (p : Parameters b k) (h : A.χ p ∈ I.Ω)
    (f : (A.induced p).Sec) (x : G) : (I.arrow p f).1.1 x =
      I.scalar ⟨_,h⟩ • I.change.identify p (((I.J ⟨_,h⟩).weyl f).1.1 x) :=
  congrArg (fun v : (B.induced p).Sec => v.1.1 x) (I.integral p h f)

private theorem normalized_values {V W Y Z : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (l : V ≃ₗ[ℂ] Y) (r : W ≃ₗ[ℂ] Z) (φ : W ≃ₗ[ℂ] V) {c c' : ℂ}
    {v : V} {u : W} {y : Y} {z : Z} (h : φ u = v) (hc : c' = c)
    (hl : y = c • l v) (hr : z = c' • r u) : l (φ (r.symm z)) = y := by
  rw [hr, hl, hc, map_smul, r.symm_apply_apply, map_smul, map_smul, h]

variable [T2Space G] (L : A.IntegralData B) (R : (A.translate w).IntegralData B')
  [ml : MeasurableSpace L.change.w.domain] [bl : BorelSpace L.change.w.domain]
  [mr : MeasurableSpace R.change.w.domain] [br : BorelSpace R.change.w.domain]
  (a : ((A.translate w).induced m).Sec →ₗ[ℂ] (A.induced m).Sec)
  (b₁ : (B'.induced m).Sec →ₗ[ℂ] (B.induced m).Sec)

theorem compact_square (hE : B'.D = B.D) (hw : R.change.w.rep = L.change.w.rep)
    (p : Parameters b k) (hl : A.χ p ∈ L.Ω) (hr : (A.translate w).χ p ∈ R.Ω)
    (vol : HEq (R.J ⟨_,hr⟩).measure (L.J ⟨_,hl⟩).measure)
    (sc : R.scalar ⟨_,hr⟩ = L.scalar ⟨_,hl⟩)
    (φ : (w.act (A.twisted p).representation).Equiv (A.twisted p).representation)
    (ha : ∀ f x, (a f).1.1 x = φ (f.1.1 x))
    (hb : ∀ f x, (b₁ f).1.1 x = L.change.identify p (φ ((R.change.identify p).symm (f.1.1 x))))
    (f : ((A.translate w).induced m).Sec) :
    b₁ (B'.chart p m (R.arrow p ((A.translate w).chart m p f))) =
      B.chart p m (L.arrow p (A.chart m p (a f))) := by
  let v := (A.translate w).chart m p f
  have hs : A.D.map φ v = A.chart m p (a f) := by
    apply A.restrict_injective p
    funext u
    change φ (((A.translate w).chart m p f).1.1 u.val) = (A.chart m p (a f)).1.1 u.val
    rw [chart_eval, chart_eval, ha]
  apply B.restrict_injective m
  funext u
  change (b₁ (B'.chart p m (R.arrow p v))).1.1 u.val =
    (B.chart p m (L.arrow p (A.chart m p (a f)))).1.1 u.val
  have ht := StandardIntegral.value_natural (w := L.change.w) (w' := R.change.w)
    (m := ml) (bm := bl) (m' := mr) (bm' := br)
    (π := A.twisted p) (σ := (A.translate w).twisted p) (L.J ⟨_,hl⟩) (R.J ⟨_,hr⟩)
    hE hw vol A.closedLevi φ v u.val
  have ht' := ht.trans (congrArg (fun g : (A.induced p).Sec =>
    ((L.J ⟨_,hl⟩).weyl g).1.1 u.val) hs)
  have hn := normalized_values (L.change.identify p).toLinearEquiv
    (R.change.identify p).toLinearEquiv φ.toLinearEquiv ht' sc
    ((B.chart_eval p m _ u).trans (L.initial_value p hl (A.chart m p (a f)) u.val))
    ((B'.chart_eval p m _ u).trans (R.initial_value p hr v u.val))
  exact (hb _ _).trans hn

omit [T2Space G] in
/-- Inverse changes of inducing coordinates are also independent of
parameters when the given change is independent. -/
theorem inverse_const (I : A.IntegralData B)
    (hi : ∀ p (v : A.A), I.change.identify p v = I.change.identify m v)
    (p : Parameters b k) (y : B.A) :
    (I.change.identify p).symm y = (I.change.identify m).symm y := by
  apply (I.change.identify p).toLinearEquiv.injective
  exact ((I.change.identify p).toLinearEquiv.apply_symm_apply y).trans
    ((hi p _).trans ((I.change.identify m).toLinearEquiv.apply_symm_apply y)).symm

/-- The reordering square at the mark, obtained from the integrals in
an open set of the ray. Neither integral has to converge at the mark. -/
theorem continue_square (hE : B'.D = B.D) (hw : R.change.w.rep = L.change.w.rep)
    (hlv : ∀ p (v : A.A), L.change.identify p v = L.change.identify m v)
    (hrv : ∀ p (v : (A.translate w).A), R.change.identify p v = R.change.identify m v)
    (hχ : A.FixedRay w m)
    (hl : LineChamber {z | A.χ (radial m z) ∈ L.Ω})
    (hr : LineChamber {z | (A.translate w).χ (radial m z) ∈ R.Ω})
    (vol : ∀ r l, HEq (R.J r).measure (L.J l).measure)
    (sc : ∀ z (l : A.χ (radial m z) ∈ L.Ω) (r : (A.translate w).χ (radial m z) ∈ R.Ω),
      R.scalar ⟨_,r⟩ = L.scalar ⟨_,l⟩)
    {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (hm : d m ≠ 0)
    (hL : Cleared A.frame B.frame L.arrow d)
    (hR : Cleared (A.translate w).frame B'.frame R.arrow d)
    (φ : (w.act (A.twisted m).representation).Equiv (A.twisted m).representation)
    (ha : ∀ f x, (a f).1.1 x = φ (f.1.1 x))
    (hb : ∀ f x, (b₁ f).1.1 x = L.change.identify m (φ ((R.change.identify m).symm (f.1.1 x))))
    (f : ((A.translate w).induced m).Sec) : b₁ (R.arrow m f) = L.arrow m (a f) := by
  refine square_on_ray (A := A) (B := B) (A' := A.translate w) (B' := B')
    hL hR hd hm a b₁ ?_ f
  obtain ⟨z,hz⟩ := hl.common hr
  refine ⟨z,?_⟩
  filter_upwards [hz] with t ht
  refine L.compact_square R a b₁ hE hw (radial m t) ht.1 ht.2 (vol _ _) (sc t ht.1 ht.2)
    (moveOnRay hχ φ t) ha ?_
  intro g x
  have hy := R.inverse_const hrv (radial m t) (g.1.1 x)
  exact (hb g x).trans ((hlv (radial m t) _).trans
    (congrArg (fun v => L.change.identify m (φ v)) hy)).symm

end IntegralData
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
