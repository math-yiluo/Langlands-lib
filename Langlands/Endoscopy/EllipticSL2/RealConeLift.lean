import Langlands.Endoscopy.EllipticSL2.RealConeInterpolation
import Langlands.Endoscopy.EllipticSL2.RealComparison

/-! # Change of presentation in singular real elliptic interpolation -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra Topology
open MeasureTheory
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

theorem interpolates_mul_units_iff {X R : Type*} (E : X → R → ℂ) (v : X → ℂ)
    (u : R → ℂˣ) :
    Interpolates (fun x r => E x r * (u r : ℂ)) v ↔ Interpolates E v := by
  rw [Interpolates.iff_relations, Interpolates.iff_relations]
  simp only [← mul_assoc, ← Finset.sum_mul, mul_eq_zero, Units.ne_zero, or_false]

theorem interpolates_equiv_iff {X Y R : Type*} (e : X ≃ Y) (E : Y → R → ℂ) (v : Y → ℂ) :
    Interpolates (E ∘ e) (v ∘ e) ↔ Interpolates E v := by
  refine ⟨fun h => ?_, fun h => h.precomp e⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h.precomp e.symm

/-- A realization of torus tests with a nonzero scalar on every lift. -/
structure Presentation (d : ℝ) (Y P : Type) where
  transport : torusTests d ≃ Y
  project : P → Torus d
  weight : P → ℂˣ
  read : Y → P → ℂ
  apply : ∀ g p, read (transport g) p = g.val (project p) * (weight p : ℂ)

namespace Presentation
variable {d : ℝ} [Fact (¬ IsSquare d)]

def genuine (d : ℝ) [Fact (¬ IsSquare d)] :
    Presentation d (realGenuineTests d) (rootCover d) where
  transport := (realGenuineTestsEquiv d).toEquiv
  project := rootProjection d
  weight := liftSign (localStatement.2.1 d).1
  read G p := G.val.val p
  apply := realGenuineTestsEquiv_apply

def auxiliary {ρ : (Extension d)ˣ →* ℂˣ} (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d) :
    Presentation d (realAuxiliaryTests ρ) (Extension d)ˣ where
  transport := (realAuxiliaryTestsEquiv hρ).toEquiv
  project := hilbertMap d
  weight := ρ
  read A y := A.val.val y
  apply := realAuxiliaryTestsEquiv_apply hρ

variable {Y P : Type} (D : Presentation d Y P)
  {S : Set (Torus d)} (σ : S → P) (O : groupTests → S → ℂ)
  {z₀ : Torus d} (hz : z₀.val.val.im = 0) (b : P) (p m c : ℂ)

/-- The source row `O` is paired with target evaluation at the chosen lift. -/
def liftedRows : groupTests ⊕ Y → S → ℂ :=
  Sum.elim O (fun g z => D.read g (σ z))

def liftedEndpoint (hz : z₀.val.val.im = 0) (b : P) (p m c : ℂ) : groupTests ⊕ Y → ℂ :=
  Sum.elim (fun f => endpoint hz p m c (.inl f)) (fun g => c * D.read g b)

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

/-- The weights on the regular set disappear by invertible rescaling.
The endpoint weight remains in both cone coefficients. -/
theorem lifted_iff (hS : ∀ z ∈ S, z.val.val.im ≠ 0)
    (hσ : ∀ z, D.project (σ z) = z.val) (hb : D.project b = z₀)
    (ho : ∀ f z, O f z = regularTransfer μ dt f.val AbsoluteValue.abs L t (-1) z.val *
      (D.weight (σ z) : ℂ)) :
    Interpolates (D.liftedRows σ O) (D.liftedEndpoint hz b p m c) ↔
      p = c * (D.weight b : ℂ) * factor μ dt L t ∧
      m = -(c * (D.weight b : ℂ) * factor μ dt L t) ∧ (c = 0 ∨ z₀ ∈ closure S) := by
  let e : groupTests ⊕ torusTests d ≃ groupTests ⊕ Y :=
    Equiv.sumCongr (Equiv.refl _) D.transport
  have hr : D.liftedRows σ O ∘ e =
      fun x z => rows μ dt L t S x z * (D.weight (σ z) : ℂ) := by
    funext x z
    cases x with
    | inl f => exact ho f z
    | inr g =>
      change D.read (D.transport g) (σ z) = g.val z.val * _
      rw [D.apply, hσ]
  have he : D.liftedEndpoint hz b p m c ∘ e =
      endpoint hz p m (c * (D.weight b : ℂ)) := by
    funext x
    cases x with
    | inl f => rfl
    | inr g =>
      change c * D.read (D.transport g) b = c * (D.weight b : ℂ) * g.val z₀
      rw [D.apply, hb, mul_comm (g.val z₀), mul_assoc]
  rw [← interpolates_equiv_iff e, hr, he, interpolates_mul_units_iff,
    interpolates_iff μ dt L t hS]
  simp only [mul_eq_zero, Units.ne_zero, or_false]

end Presentation
end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
