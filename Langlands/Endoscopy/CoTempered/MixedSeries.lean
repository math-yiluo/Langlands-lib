import Langlands.Endoscopy.CoTempered.PairedCoordinates
import Langlands.Endoscopy.CoTempered.ClassicalDiagram

/-! # Restriction of the compact series to the standard exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology Mixed

universe g r w
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}

/-- Regularity in the charts of the two indicated series. -/
def Series.RegularMap (A B : Series.{g,r,0} ℂ K)
    (T : ∀ s, (A.induced s).act.IntertwiningMap (B.induced s).act) : Prop :=
  Charts.Holomorphic A.induced B.induced (A.chart 0) (B.chart 0) T

set_option maxHeartbeats 900000 in
theorem CompactDiagram.regularArrows (D : CompactDiagram.{g,r} K)
    (h₁ : D.P₂.RegularMap D.left.P₁ D.left.reorder)
    (h₂ : D.left.P₁.RegularMap D.left.P₀ (fun s => (D.left.column s).long))
    (h₃ : D.P₂.RegularMap D.wP₂ D.sorted)
    (h₄ : D.wP₂.RegularMap D.right.P₁ D.right.reorder)
    (h₅ : D.right.P₁.RegularMap D.right.P₀ (fun s => (D.right.column s).long))
    (h₆ : D.I.RegularMap D.wI D.maximal) : D.intermediate.RegularArrows :=
  ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

namespace Series

variable (A B : Series.{g,r,0} (Parameters b k) K) (e : Fin k → ℝ)

def onLine : Series.{g,r,0} ℂ K := { A with χ := fun s => A.χ (exponents b e s) }

theorem chart_chart (p q r : Parameters b k) (f : (A.induced p).Sec) :
    A.chart q r (A.chart p q f) = A.chart p r f := by
  apply A.restrict_injective r
  rw [A.restrict_chart, A.restrict_chart, A.restrict_chart]

theorem analytic_exponents : AnalyticAt ℂ (exponents b e) 0 := by
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
  · exact analyticAt_const

/-- Change the base point of both charts from the origin of the full
parameter space to the marked exponent, then divide the coefficients. -/
theorem regular_onLine (T : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act)
    {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hne : d (exponents b e 0) ≠ 0) (h : Cleared A.frame B.frame T d) :
    (A.onLine e).RegularMap (B.onLine e) (fun s => T (exponents b e s)) := by
  intro f ℓ
  let p := exponents b e
  change (A.induced (p 0)).Sec at f
  change Module.Dual ℂ (B.induced (p 0)).Sec at ℓ
  obtain ⟨a, ha, heq⟩ := h (A.chart (p 0) 0 f) (ℓ.comp (B.chart 0 (p 0)).toLinearMap)
  have hp : AnalyticAt ℂ p 0 := analytic_exponents e
  have hd' : AnalyticAt ℂ (d ∘ p) 0 := (hd _ (Set.mem_univ _)).comp hp
  apply (((ha _ (Set.mem_univ _)).comp hp).div hd' hne).congr
  filter_upwards [hd'.continuousAt.eventually_ne hne] with s hs
  change a (p s) / d (p s) = ℓ (B.chart (p s) (p 0) (T (p s) (A.chart (p 0) (p s) f)))
  rw [← heq (p s) hs]
  change d (p s) * ℓ (B.chart 0 (p 0) (B.chart (p s) 0
    (T (p s) (A.chart 0 (p s) (A.chart (p 0) 0 f))))) / d (p s) = _
  change d (p s) ≠ 0 at hs
  rw [A.chart_chart, B.chart_chart, mul_div_cancel_left₀ _ hs]

end Series

namespace Mixed

/-- The six operators before restriction. The sorted target is obtained
by translating the whole series, including the inducing twists. -/
structure UpperSeries (b : ℕ+) (k : ℕ) (K : OpenSubgroup G) where
  P₂ : Series.{g,r,0} (Parameters b k) K
  w₂ : Lift P₂.D P₂.D
  P₁ : Series.{g,r,0} (Parameters b k) K
  P₀ : Series.{g,r,0} (Parameters b k) K
  wP₁ : Series.{g,r,0} (Parameters b k) K
  wP₀ : Series.{g,r,0} (Parameters b k) K
  reorder : ∀ p, (P₂.induced p).act.IntertwiningMap (P₁.induced p).act
  long : ∀ p, (P₁.induced p).act.IntertwiningMap (P₀.induced p).act
  bottom : ∀ p, (P₀.induced p).act.IntertwiningMap (wP₀.induced p).act
  sorted : ∀ p, (P₂.induced p).act.IntertwiningMap ((P₂.translate w₂).induced p).act
  reorder' : ∀ p, ((P₂.translate w₂).induced p).act.IntertwiningMap (wP₁.induced p).act
  long' : ∀ p, (wP₁.induced p).act.IntertwiningMap (wP₀.induced p).act
  admOne : IsAdmissible (P₁.induced 0).act
  admZero : IsAdmissible (P₀.induced 0).act
  admTwo' : IsAdmissible ((P₂.translate w₂).induced 0).act
  admOne' : IsAdmissible (wP₁.induced 0).act

namespace UpperSeries
variable (A : UpperSeries.{g,r} b k K) (e : Fin k → ℝ)

def rectangle (p : Parameters b k) : Rectangle.{g,r} G :=
  ⟨A.P₂.induced p, A.P₁.induced p, A.P₀.induced p, (A.P₂.translate A.w₂).induced p,
    A.wP₁.induced p, A.wP₀.induced p, A.reorder p, A.long p, A.bottom p, A.sorted p,
    A.reorder' p, A.long' p⟩

def models : Models A.rectangle K :=
  ⟨A.P₂.frame, A.P₁.frame, A.P₀.frame, (A.P₂.translate A.w₂).frame, A.wP₁.frame, A.wP₀.frame,
    A.admOne, A.admZero, A.admTwo', A.admOne'⟩

/-- Realization of an image on the exponent line. The last identity
specifies the inclusion on the compact open subgroup. -/
structure Image (P₁ P₀ I : Series.{g,r,0} ℂ K)
    (T : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act) where
  quotient : ∀ s, (P₁.induced s).act.IntertwiningMap (I.induced s).act
  onto : ∀ s, Function.Surjective (quotient s)
  inclusion : ∀ s, (I.induced s).act.IntertwiningMap (P₀.induced s).act
  injective : ∀ s, Function.Injective (inclusion s)
  factor : ∀ s, (inclusion s).comp (quotient s) = T s
  value : I.A →ₗ[ℂ] P₀.A
  compact : ∀ s f (u : K), (inclusion s f).1.1 (u : G) = value (f.1.1 (u : G))

theorem Image.regular {P₁ P₀ I : Series.{g,r,0} ℂ K}
    {T : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act}
    (J : Image P₁ P₀ I T) (h : P₁.RegularMap P₀ T) :
    P₁.RegularMap P₀ (fun s => (J.inclusion s).comp (J.quotient s)) := by
  rw [funext J.factor]
  exact h

/-- The two factorizations of the long operators on the exponent line,
with the maximal arrow and the middle identification. -/
structure Images where
  I : Series.{g,r,0} ℂ K
  w : Lift I.D I.D
  left : Image (A.P₁.onLine e) (A.P₀.onLine e) I (fun s => A.long (exponents b e s))
  right : Image (A.wP₁.onLine e) (A.wP₀.onLine e) (I.translate w)
    (fun s => A.long' (exponents b e s))
  maximal : ∀ s, (I.induced s).act.IntertwiningMap ((I.translate w).induced s).act
  atOne : ((A.wP₁.onLine e).induced 0).act.Equiv ((A.P₁.onLine e).induced 0).act

namespace Images
variable {A e} (D : A.Images e)

def diagram : WeylDiagram.{g,r} K where
  P₂ := A.P₂.onLine e
  I := D.I
  w₂ := A.w₂
  w := D.w
  left := ⟨A.P₁.onLine e, A.P₀.onLine e, fun s => A.reorder (exponents b e s),
    D.left.quotient, D.left.onto, D.left.inclusion, D.left.injective, D.left.value, D.left.compact⟩
  right := ⟨A.wP₁.onLine e, A.wP₀.onLine e, fun s => A.reorder' (exponents b e s),
    D.right.quotient, D.right.onto, D.right.inclusion, D.right.injective, D.right.value,
    D.right.compact⟩
  sorted := fun s => A.sorted (exponents b e s)
  maximal := D.maximal
  atOne := D.atOne

def bottom (s : ℂ) : (D.diagram.compact.fiber s).Bottom := A.bottom (exponents b e s)

theorem restrict (s : ℂ) : A.rectangle (exponents b e s) =
    (D.diagram.compact.fiber s).rectangle (D.bottom s) := by
  unfold rectangle
  rw [← D.left.factor s, ← D.right.factor s]
  rfl

set_option maxHeartbeats 1300000 in
theorem regular {d : Parameters b k → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hne : d (exponents b e 0) ≠ 0) (h : A.models.RegularFive d)
    (hm : Charts.Holomorphic D.I.induced (D.I.translate D.w).induced
      (D.I.chart 0) ((D.I.translate D.w).chart 0) D.maximal) :
    D.diagram.compact.intermediate.RegularArrows := by
  apply D.diagram.compact.regularArrows
  · exact A.P₂.regular_onLine A.P₁ e A.reorder hd hne h.1
  · exact D.left.regular (A.P₁.regular_onLine A.P₀ e A.long hd hne h.2.1)
  · exact A.P₂.regular_onLine (A.P₂.translate A.w₂) e A.sorted hd hne h.2.2.1
  · exact (A.P₂.translate A.w₂).regular_onLine A.wP₁ e A.reorder' hd hne h.2.2.2.1
  · exact D.right.regular (A.wP₁.regular_onLine A.wP₀ e A.long' hd hne h.2.2.2.2)
  · exact hm

/-- Only the bottom operator needs the extra moving root factors. -/
def upper (mixed : MixedLineStatement.{g,r}) {d : Parameters b k → ℂ} (l : List (Factor b k))
    (hd : AnalyticOnNhd ℂ d Set.univ) (hne : d (exponents b e 0) ≠ 0)
    (h : A.models.RegularFive d)
    (hb : Cleared A.P₀.frame A.wP₀.frame A.bottom (fun p => d p * poles l p))
    {W : Type w} [Group W] (w₁ w₂ u : W) (hc : Commute u w₁)
    (hi : ∀ p, (∀ i, (p i).re = 0) → (A.rectangle p).TemperedValues w₁ w₂ u) :
    UpperLine.{g,r,w} b D.diagram.compact.fiber D.bottom where
  W := W
  w₁ := w₁
  w₂ := w₂
  u := u
  commute := hc
  length := k
  e := e
  X := A.rectangle
  imaginary := hi
  regular := (mixed b e A.rectangle K A.models d l hd hne h hb).2.mono fun _ h => h.2
  restrict := Eventually.of_forall D.restrict

end Images
end UpperSeries
end Mixed
end Langlands.Endoscopy.CoTempered.MainDiagram
