import Langlands.Endoscopy.GenericIntertwining.Models
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The Jacquet integral for generic normalized induction

AGIKMS §1.8 gives the integral and uses its holomorphic continuation. Here
continuation is tested on a complex line of inducing representations by
flat sections. A convergence region belongs to one Jacquet family at a time.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Constancy of the restriction of a section to the compact model. -/
def Flat (D : Parabolic G) (K : Subgroup G) (π : ℂ → Representation ℂ D.M V)
    (f : ∀ z, D.sections (π z)) : Prop :=
  ∀ z k, k ∈ K → D.eval (π z) (f z) k = D.eval (π 0) (f 0) k

variable [MeasurableSpace G]

/-- The group and measure in the Jacquet integral. For a standard parabolic
one takes `opp` to be the opposite radical and `long` the Tits lift of the
ambient longest element times the Levi longest element. -/
structure JacquetCell (U : Subgroup G) where
  opp : Subgroup G
  long : G
  domain : Subgroup G
  mem_domain : ∀ n : G, n ∈ domain ↔ long⁻¹ * n * long ∈ opp
  le : domain ≤ U
  μ : Measure domain
  haar : μ.IsHaarMeasure

namespace JacquetCell

variable {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ) (D : Parabolic G)

/-- Scalar integrand with the inverse Whittaker character and the inverse
of the chosen long representative on the left. -/
def integrand (π : Representation ℂ D.M V) (ω : Module.Dual ℂ V)
    (f : D.sections π) (n : c.domain) : ℂ :=
  ω (D.eval π f (c.long⁻¹ * n.val)) * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹

/-- Absolute convergence and the represented scalar. -/
def HasIntegral (π : Representation ℂ D.M V) (ω : Module.Dual ℂ V)
    (f : D.sections π) (a : ℂ) : Prop :=
  Integrable (c.integrand χ D π ω f) c.μ ∧ (∫ n, c.integrand χ D π ω f n ∂c.μ) = a

/-- Holomorphic continuation along a line through parameter zero. The
compatibility of the line with unramified twisting and the Whittaker datum
on the Levi are separate hypotheses. -/
structure Continues (K : Subgroup G) (π : ℂ → Representation ℂ D.M V)
    (ω : Module.Dual ℂ V) (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z)))
    (S A : Set ℂ) : Prop where
  compact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)
  iwasawa : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val
  lifts : ∀ f₀ : D.sections (π 0), ∃ f : ∀ z, D.sections (π z), Flat D K π f ∧ f 0 = f₀
  zero : 0 ∈ S
  connected : IsPreconnected S
  openSet : IsOpen S
  region : A ⊆ S
  openRegion : IsOpen A
  nonempty : A.Nonempty
  integral : ∀ z ∈ A, ∀ f : D.sections (π z), c.HasIntegral χ D (π z) ω f ((Ω z).val f)
  analytic : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    AnalyticOnNhd ℂ (fun z => (Ω z).val (f z)) S

variable {c χ D} {K : Subgroup G} {π : ℂ → Representation ℂ D.M V}
    {ω : Module.Dual ℂ V} {Ω Ω' : ∀ z, Whittaker.functionals U χ (D.ind (π z))}
    {S A : Set ℂ}

/-- Identify the value at zero by comparison of a single scalar analytic
family with the convergent integral. -/
theorem Continues.eval_zero (h : c.Continues χ D K π ω Ω S A)
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f)
    {b : ℂ → ℂ} (hb : AnalyticOnNhd ℂ b S)
    (hi : ∀ z ∈ A, c.HasIntegral χ D (π z) ω (f z) (b z)) :
    (Ω 0).val (f 0) = b 0 := by
  obtain ⟨a, ha⟩ := h.nonempty
  apply (h.analytic f hf).eqOn_of_preconnected_of_eventuallyEq hb h.connected (h.region ha) _ h.zero
  filter_upwards [h.openRegion.mem_nhds ha] with z hz
  exact (h.integral z hz (f z)).2.symm.trans (hi z hz).2

/-- Two continuations on the same region determine the same functional at
zero on the full induced representation. -/
theorem Continues.unique_zero (h : c.Continues χ D K π ω Ω S A)
    (h' : c.Continues χ D K π ω Ω' S A) : Ω 0 = Ω' 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := h.lifts f₀
  exact h.eval_zero hf (h'.analytic f hf) (fun z hz => h'.integral z hz (f z))

end JacquetCell

end Langlands.Endoscopy.GenericIntertwining
