import Langlands.Endoscopy.GenericIntertwining.WallEvaluations
import Langlands.Endoscopy.GenericIntertwining.IteratedProbe

/-! # Compact Jacquet tests for a common-Levi entry -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic
open Whittaker

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {M K U : Subgroup G} {χ : U →* ℂˣ}
    {Q R : LeviParabolic M} {π : ℂ → Representation ℂ M V}

/-- One chamber and a compact piece of its open Jacquet cell. -/
structure ChamberCell (Q : LeviParabolic M) (K : Subgroup G) (π : ℂ → Representation ℂ M V)
    (U : Subgroup G) (χ : U →* ℂˣ) where
  cell : JacquetCell U
  ω : Module.Dual ℂ V
  Ω : ∀ z, functionals U χ (Q.toParabolic.ind (π z))
  S : Set ℂ
  B : Set ℂ
  continues : cell.Continues χ Q.toParabolic K π ω Ω S B
  window : cell.Window χ Q.toParabolic K
  smooth : IsSmooth ((π 0).comp Q.split.projection)
  seed : V
  nonzero : ω seed ≠ 0
  dimension : Module.finrank ℂ (functionals U χ (Q.toParabolic.ind (π 0))) = 1

namespace ChamberCell
variable (a : Q.ChamberCell K π U χ) (b : R.ChamberCell K π U χ)

def form (z : ℂ) := (a.Ω z).val

omit [BorelSpace G] in
theorem analytic {z : ℂ} (hz : z ∈ a.S) : Q.AnalyticTestAt K π a.form z :=
  fun f hf => a.continues.analytic f (fun t => hf t 0) z hz

def test (z : ℂ) := a.window.test a.continues a.smooth a.seed z

omit [BorelSpace G] in
theorem flat : Q.Flat K π a.test := by
  have h := a.window.test_flat a.continues a.smooth a.seed
  exact fun s t k hk => (h s k hk).trans (h t k hk).symm

theorem one {z : ℂ} (hz : z ∈ a.S) : a.form z (a.test z) = 1 :=
  a.window.test_one a.continues a.smooth a.nonzero hz

def unit : Q.UnitEvaluation K π a.form U χ :=
  ⟨a.dimension, a.test 0, a.one a.continues.zero, a.analytic a.continues.zero⟩

theorem fiber (X : Q.FlatPicture K π) (z : ℂ) : X.fiber z a.unit.vector = a.test z :=
  X.fiber_apply a.flat z

/-- Iwasawa coordinates in the target cell. -/
def factors (n : b.cell.domain) : R.P × K :=
  let h := b.continues.iwasawa (b.cell.long⁻¹ * (n : G))
  (h.choose, h.choose_spec.choose)

omit [BorelSpace G] in
theorem factors_mul (n : b.cell.domain) :
    b.cell.long⁻¹ * (n : G) = ((b.factors n).1 : G) * ((b.factors n).2 : G) :=
  (b.continues.iwasawa _).choose_spec.choose_spec

def readAt (t : ℂ) (p : R.P) : Module.Dual ℂ V :=
  b.ω.comp (twist R.toParabolic.half.toMonoidHom ((π t).comp R.split.projection) p)

variable [LocallyCompactSpace M] [MeasurableSpace (WeylQuotient Q.N R.N 1)]
    (μ : Measure (WeylQuotient Q.N R.N 1)) {z : ℂ} (hs : IsSmooth (π z))

/-- The source is evaluated from its compact window. The target algebraic
functional is averaged over a level fixing the evaluation of every image. -/
def inner (g : G) (ℓ : Module.Dual ℂ V) (q : WeylQuotient Q.N R.N 1) : ℂ :=
  ((Q.directLift R).smoothRead hs (a.test z) g ℓ).val
    (a.window.value (π z) (a.window.normalize a.ω a.seed) ((Quotient.out q : R.N).val * g))

variable {μ} {J : SameLeviFamily M (π z)}

theorem inner_spec (hj : Q.Realizes R (π z) μ (J Q R)) (g : G) (ℓ : Module.Dual ℂ V) :
    Integrable (a.inner hs g ℓ (R := R)) μ ∧
      (∫ q, a.inner hs g ℓ q ∂μ) = ℓ (R.toParabolic.eval (π z) (J Q R (a.test z)) g) := by
  have he : a.inner hs g ℓ (R := R) = (Q.directLift R).scalarRead hs (a.test z) g ℓ := by
    funext q
    unfold inner Lift.scalarRead test
    rw [a.window.test_eval]
    simp only [directLift, inv_one, one_mul]
  rw [he]
  have hv := (Q.directLift R).integral_scalarRead (direct_realizes J hj) hs (a.test z) g ℓ
  change _ ∧ _ = ℓ (R.toParabolic.eval (π z) (J Q R (a.test z)) (1⁻¹ * g)) at hv
  rwa [inv_one, one_mul] at hv

variable (μ)

def outer (t : ℂ) (n : b.cell.domain) : ℂ :=
  (∫ q, a.inner hs ((b.factors n).2 : G) (b.readAt t (b.factors n).1) q ∂μ) *
    (χ (Subgroup.inclusion b.cell.le n) : ℂ)⁻¹

def iterated (t : ℂ) := ∫ n, a.outer b μ hs t n ∂b.cell.μ

variable {μ}

theorem outer_eq (hj : Q.Realizes R (π z) μ (J Q R))
    {F : ∀ t, R.toParabolic.sections (π t)} (hF : R.Flat K π F) (he : F z = J Q R (a.test z))
    (t : ℂ) : a.outer b μ hs t = b.cell.integrand χ R.toParabolic (π t) b.ω (F t) := by
  funext n
  unfold outer JacquetCell.integrand
  rw [(a.inner_spec hs hj _ _).2, ← he, b.factors_mul n, OpenCell.eval_mul]
  exact congrArg (fun v => b.readAt t (b.factors n).1 v *
    (χ (Subgroup.inclusion b.cell.le n) : ℂ)⁻¹) (hF z t _ (b.factors n).2.property)

theorem iterated_spec (hj : Q.Realizes R (π z) μ (J Q R)) (Y : R.FlatPicture K π) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f b.S ∧
      (∀ t ∈ b.B, Integrable (a.outer b μ hs t) b.cell.μ ∧ a.iterated b μ hs t = f t) ∧
      f z = b.form z (J Q R (a.test z)) := by
  obtain ⟨F, hF, he⟩ := Y.extensions z (J Q R (a.test z))
  refine ⟨fun t => b.form t (F t), b.continues.analytic F (fun t => hF t 0), fun t ht => ?_,
    congrArg (b.form z) he⟩
  unfold iterated
  rw [a.outer_eq b hs hj hF he t]
  exact b.continues.integral t ht (F t)

/-- An analytic quotient for the second integral, with prescribed scalar
comparison on the diagonal. The two convergence regions may be disjoint. -/
def Calculates (μ : Measure (WeylQuotient Q.N R.N 1)) {z : ℂ} (hs : IsSmooth (π z))
    (c d : ℂ) : Prop :=
  ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A b.S ∧ AnalyticOnNhd ℂ B b.S ∧
    (∀ t ∈ b.B, B t * a.iterated b μ hs t = A t) ∧ B z ≠ 0 ∧ c * A z = B z * d

theorem compare (hj : Q.Realizes R (π z) μ (J Q R)) (Y : R.FlatPicture K π) (hz : z ∈ b.S)
    {c d : ℂ} (hc : a.Calculates b μ hs c d) : c * b.form z (J Q R (a.test z)) = d := by
  obtain ⟨A, B, hA, hB, hi, hn, hv⟩ := hc
  obtain ⟨f, hf, ht, he⟩ := a.iterated_spec b hs hj Y
  obtain ⟨t, h⟩ := b.continues.nonempty
  have e : B z * f z = A z := by
    apply (hB.mul hf).eqOn_of_preconnected_of_eventuallyEq hA b.continues.connected
      (b.continues.region h) _ hz
    filter_upwards [b.continues.openRegion.mem_nhds h] with s h'
    exact (congrArg (B s * ·) (ht s h').2.symm).trans (hi s h')
  apply mul_left_cancel₀ hn
  rw [← he, mul_left_comm, e, hv]

end ChamberCell
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
