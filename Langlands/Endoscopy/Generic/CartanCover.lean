import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! # Weighted change of variables for finitely many Cartan charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory

universe u o

/-- A branch from a piece of the parameter space to a Cartan. Different
branches may cover the same points on either side. -/
structure CartanBranch {X : Type u} {Ω : Type o} [MeasurableSpace X] [MeasurableSpace Ω]
    (dx : Measure X) (m : Measure Ω) where
  region : Set X
  domain : Set Ω
  region_meas : MeasurableSet region
  domain_meas : MeasurableSet domain
  lift : Ω → X
  param : X → Ω
  measurable : Measurable param
  preserves : MeasurePreserving lift (m.restrict domain) (dx.restrict region)
  section_eq : ∀ w ∈ domain, param (lift w) = w
  weight : X → ℂ
  weight_meas : Measurable weight
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ region, ‖weight x‖ ≤ M

/-- Each Cartan has a finite family of branches, with its own reference measure. -/
structure CartanCover {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    {Ω : Type o} [MeasurableSpace Ω] (dx : ∀ i, Measure (X i)) (m : Measure Ω) where
  count : Fin n → ℕ
  chart : ∀ i, Fin (count i) → CartanBranch (dx i) m

namespace CartanCover
variable {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    {Ω : Type o} [MeasurableSpace Ω] {dx : ∀ i, Measure (X i)} {m : Measure Ω}
    (C : CartanCover dx m)

/-- Sum the contributions of the parameters above a Cartan point. -/
def pull (b : Ω → ℂ) (i : Fin n) (x : X i) : ℂ :=
  ∑ j, (C.chart i j).region.indicator
    (fun z => (C.chart i j).weight z * b ((C.chart i j).param z)) x

/-- Sum the Cartan contributions at a parameter, including the Weyl coefficients. -/
def push (a : Fin n → ℂ) (f : ∀ i, X i → ℂ) (w : Ω) : ℂ :=
  ∑ i, a i * ∑ j, (C.chart i j).domain.indicator
    (fun v => (C.chart i j).weight ((C.chart i j).lift v) * f i ((C.chart i j).lift v)) w

end CartanCover

/-- A measurable parameter weight need only be bounded on the part of each
branch seen by the given Cartan integrand. -/
def CartanCoverStatement : Prop :=
  ∀ {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    {Ω : Type o} [MeasurableSpace Ω] {dx : ∀ i, Measure (X i)} {m : Measure Ω}
    (C : CartanCover dx m) (a : Fin n → ℂ) (f : ∀ i, X i → ℂ) (b : Ω → ℂ),
    (∀ i, Integrable (f i) (dx i)) → Measurable b →
    (∀ i j, ∃ M : ℝ, ∀ x ∈ (C.chart i j).region, f i x ≠ 0 →
      ‖b ((C.chart i j).param x)‖ ≤ M) →
    Integrable (fun w => b w * C.push a f w) m ∧
    (∑ i, a i * ∫ x, f i x * C.pull b i x ∂dx i) = ∫ w, b w * C.push a f w ∂m

end Langlands.Endoscopy.Generic
