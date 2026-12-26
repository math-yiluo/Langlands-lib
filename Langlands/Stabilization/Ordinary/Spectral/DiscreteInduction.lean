import Langlands.Stabilization.Ordinary.Spectral.DiscreteIndices
import Langlands.Stabilization.Ordinary.Spectral.DiscreteTransfer

/-! Recursive discrete forms on ordinary global endoscopic data. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open AdelicDiscrete DiscreteCoverage

universe w u
variable {F : Type} [Field F] [NumberField F]

/-- A global endoscopic setting together with the ordinary discrete trace
and a common choice of source levels for transfers out of this group. -/
structure Site (F : Type) [Field F] [NumberField F] where
  S : Setting F
  data : DiscreteSystem.{w} S.G
  level : data.Level
  estimated : ∀ t M, Refines level M → ∀ f, M.Estimated t f
  levels : TransferLevels S.G

abbrev Site.Test (X : Site.{w} F) := Tests X.data

def Site.ordinary (X : Site.{w} F) (t : ℝ) : X.Test →ₗ[ℂ] ℂ :=
  distribution X.level (X.estimated t)

/-- Realization, auxiliary extension and transfer to the site for a proper
class. The nonnegative shift is a parameter for the imaginary differential
of the auxiliary character in the chosen infinitesimal coordinates. -/
structure Link (X : Site.{w} F) (c : ProperClass X.S) (Y : Site.{w} F) where
  rep : X.S.RealizedRepresentative c.val
  setup : TransferSetup rep.realization X.data.ζ
  source : setup.sourceLevels = X.levels
  target : HEq setup.targetLevels Y.levels
  quasi : IsQuasiSplit (setup.aux.H.component setup.aux.index).G
  transfer : TransferData setup
  levels : Restrictions transfer Y.data
  valid : levels.Valid
  shift : ℝ≥0

namespace Link

variable {X Y : Site.{w} F} {c : ProperClass X.S} (E : Link X c Y)

include E in
theorem decrease (h : DimensionBounds F) :
    Descent.inductionRank Y.S.G < Descent.inductionRank X.S.G := by
  rw [E.levels.group]
  exact rank_lt h c E.rep E.setup.aux E.quasi

include E in
theorem target_quasi : Y.S.G.toMultipleGroup.IsQuasiSplit := by
  rw [E.levels.group]
  exact ⟨E.setup.aux.index, E.quasi⟩

end Link

/-- A family closed under passing to the auxiliary systems of proper data.
The support bound is imposed on transfer classes, independently of any
scalar distribution on the auxiliary groups. -/
structure Diagram (F : Type) [Field F] [NumberField F] (ι : Type u) where
  site : ι → Site.{w} F
  next : ∀ i, ProperClass (site i).S → ι
  link : ∀ i c, Link (site i) c (site (next i c))
  dimensions : DimensionBounds F
  finite : EllipticFinitenessStatement
  support : ∀ i (x : (site i).Test), ∃ V, (site i).S.IsAdmissible V ∧
    DenseInertiaOutside (site i).S V ∧ ∀ c : ProperClass (site i).S,
      c.val ∉ Set.range (Setting.EellOutside.toEell (S := (site i).S) (V := V)) →
      (link i c).valid.transferMap x = 0

namespace Diagram

variable {ι : Type u} (A : Diagram.{w,u} F ι)

abbrev Forms (i : ι) := ℝ → (A.site i).Test →ₗ[ℂ] ℂ

def rank (i : ι) := Descent.inductionRank (A.site i).S.G

theorem decrease (i : ι) (c : ProperClass (A.site i).S) : A.rank (A.next i c) < A.rank i :=
  (A.link i c).decrease A.dimensions

/-- Evaluation on a representative at the translated radius. -/
private def pull (i : ι) (c : ProperClass (A.site i).S) (s : A.Forms (A.next i c))
    (t : ℝ) : (A.site i).Test →ₗ[ℂ] ℂ :=
  (s (t + (A.link i c).shift)).comp (A.link i c).valid.representative

private def terms (i : ι) (s : ∀ c, A.Forms (A.next i c)) (t : ℝ)
    (x : (A.site i).Test) (c : ProperClass (A.site i).S) : ℂ :=
  ((A.site i).S.iota c.val : ℂ) * A.pull i c (s c) t x

private theorem finite_terms (i : ι) (s : ∀ c, A.Forms (A.next i c)) (t : ℝ)
    (x : (A.site i).Test) : (Function.support (A.terms i s t x)).Finite := by
  obtain ⟨V, hv, hd, hx⟩ := A.support i x
  refine SupportedOutside.finite (V := V) ?_ A.finite hv hd
  intro c hc
  unfold terms pull
  rw [LinearMap.comp_apply, (A.link i c).valid.representative_zero (hx c hc), map_zero, mul_zero]

private theorem summable_terms (i : ι) (s : ∀ c, A.Forms (A.next i c)) (t : ℝ)
    (x : (A.site i).Test) : Summable (A.terms i s t x) :=
  summable_of_hasFiniteSupport (A.finite_terms i s t x)

private def sum (i : ι) (s : ∀ c, A.Forms (A.next i c)) (t : ℝ) : (A.site i).Test →ₗ[ℂ] ℂ where
  toFun x := ∑' c, A.terms i s t x c
  map_add' x y := by
    rw [← (A.summable_terms i s t x).tsum_add (A.summable_terms i s t y)]
    exact tsum_congr fun c => by simp only [terms, map_add, mul_add]
  map_smul' a x := by
    change _ = a * _
    rw [← tsum_mul_left]
    refine tsum_congr fun c => ?_
    unfold terms
    rw [map_smul, smul_eq_mul]
    exact mul_left_comm _ _ _

/-- Ordinary trace minus the proper terms. For a quasisplit site this is
the recursively defined candidate stable distribution. -/
def residual : ∀ i, A.Forms i :=
  (measure A.rank).wf.fix (C := A.Forms) fun i rec t =>
    (A.site i).ordinary t - A.sum i (fun c => rec (A.next i c) (A.decrease i c)) t

/-- The proper part of the endoscopic distribution. -/
def proper (i : ι) : A.Forms i := A.sum i fun c => A.residual (A.next i c)

theorem residual_eq (i : ι) (t : ℝ) :
    A.residual i t = (A.site i).ordinary t - A.proper i t := by
  rw [residual, WellFounded.fix_eq]
  rfl

/-- The quasisplit subtraction of (7.11), before the proof of stability. -/
def stable (i : ι) (_hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) : A.Forms i :=
  A.residual i

/-- The term in (7.11) before multiplication by the elliptic coefficient. -/
def transferred (i : ι) (c : ProperClass (A.site i).S) : A.Forms i :=
  A.pull i c (A.stable (A.next i c) (A.link i c).target_quasi)

/-- The exact lower-group nullity used to evaluate the proper terms. -/
def LowerNull (i : ι) (t : ℝ) : Prop :=
  ∀ c, (A.link i c).levels.kernel ≤ LinearMap.ker
    (A.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift))

theorem transferred_match (i : ι) (t : ℝ) (hs : A.LowerNull i t)
    (c : ProperClass (A.site i).S) (j : (A.link i c).levels.I)
    {f : (A.link i c).setup.source.At ((A.link i c).levels.places j)}
    {g : (A.link i c).setup.target.At ((A.link i c).levels.places j)}
    (m : IsTransferAt (A.link i c).transfer ((A.link i c).levels.places j) f g) :
    A.transferred i c t (((A.link i c).levels.source j).adelic f) =
      A.stable (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift)
        (((A.link i c).levels.target j).adelic g) :=
  (A.link i c).valid.eval_match _ (hs c) (i := j) m

theorem proper_hasSum (i : ι) (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun c : ProperClass (A.site i).S =>
      ((A.site i).S.iota c.val : ℂ) * A.transferred i c t x) (A.proper i t x) := by
  exact (A.summable_terms i (fun c => A.residual (A.next i c)) t x).hasSum

/-- The endoscopic expression with the separate quasisplit term. -/
def endoscopic (i : ι) (t : ℝ) : (A.site i).Test →ₗ[ℂ] ℂ :=
  A.proper i t + if hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit then A.stable i hq t else 0

theorem endoscopic_quasi (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) :
    A.endoscopic i t = (A.site i).ordinary t := by
  rw [endoscopic, dite_eq_left hq, stable, A.residual_eq, add_sub_cancel]

theorem endoscopic_other (i : ι) (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) :
    A.endoscopic i t = A.proper i t := by
  rw [endoscopic, dite_eq_right hq, add_zero]

/-- The proper evaluations, augmented by the quasisplit residual if needed. -/
def evaluation (i : ι) (t : ℝ) (x : (A.site i).Test) : (A.site i).S.Eell → ℂ :=
  full (fun c => A.transferred i c t x) (A.residual i t x)

theorem endoscopic_hasSum (i : ι)
    (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
    (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
    (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun c => ((A.site i).S.iota c : ℂ) * A.evaluation i t x c)
      (A.endoscopic i t x) := by
  have h := weighted_hasSum hp hi (fun c => A.transferred i c t x)
    (A.proper_hasSum i t x) (A.residual i t x)
  unfold endoscopic
  rw [LinearMap.add_apply]
  split_ifs at h ⊢ <;> exact h

end Diagram
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
