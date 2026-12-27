import Langlands.Endoscopy.EllipticSL2.RealProductOrbits
import Langlands.Endoscopy.EllipticSL2.RealConeLift

/-! # Lifted tests and finite products of singular orbital integrals -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {I J : Type*} [Fintype I] {d : I → ℝ} {Y P : I → Type}
  (D : ∀ i, Presentation (d i) (Y i) (P i))

/-- The projection of a tuple of lifts. -/
def project (y : ∀ i, P i) : Points d := fun i => (D i).project (y i)

/-- The product of the weights associated to a tuple of lifts. -/
def weight (y : ∀ i, P i) : ℂˣ := ∏ i, (D i).weight (y i)

def transport : Tests d ≃ (∀ i, Y i) := Equiv.piCongrRight fun i => (D i).transport

def read (g : ∀ i, Y i) (y : ∀ i, P i) : ℂ := ∏ i, (D i).read (g i) (y i)

theorem read_transport (g : Tests d) (y : ∀ i, P i) :
    read D (transport D g) y = ev g (project D y) * (weight D y : ℂ) := by
  change (∏ i, (D i).read ((D i).transport (g i)) (y i)) = _
  simp only [Presentation.apply, Finset.prod_mul_distrib, ev, project, weight, Units.coe_prod]

variable {X R : Type*} (O : X → R → ℂ) (σ : R → ∀ i, P i)

/-- Pair source rows with a pure tensor of target tests evaluated at the chosen lifts. -/
def liftedRows : X ⊕ (∀ i, Y i) → R → ℂ := Sum.elim O (fun g r => read D g (σ r))

variable [Fintype J] (B : X → ℂ) (b : J → ∀ i, P i) (c : J → ℂ)

def liftedValues : X ⊕ (∀ i, Y i) → ℂ :=
  Sum.elim B (fun g => ∑ j, c j * read D g (b j))

/-- Units attached to sampled rows cancel. Each prescribed evaluation retains its own unit. -/
theorem lifted_iff {S : Set (Points d)} {z : J → Points d}
    (E O : X → S → ℂ) (σ : S → ∀ i, P i)
    (hσ : ∀ r, project D (σ r) = r.val) (hb : ∀ j, project D (b j) = z j)
    (ho : ∀ f r, O f r = E f r * (weight D (σ r) : ℂ)) :
    Interpolates (liftedRows D O σ) (liftedValues D B b c) ↔
      Interpolates (pairedRows S E) (Sum.elim B (distribution z fun j => c j * (weight D (b j) : ℂ))) := by
  let e := Equiv.sumCongr (Equiv.refl X) (transport D)
  have hr : liftedRows D O σ ∘ e =
      fun x r => pairedRows S E x r * (weight D (σ r) : ℂ) := by
    funext x r
    cases x with
    | inl f => exact ho f r
    | inr g =>
      change read D (transport D g) (σ r) = ev g r.val * _
      rw [read_transport, hσ]
  have hv : liftedValues D B b c ∘ e =
      Sum.elim B (distribution z fun j => c j * (weight D (b j) : ℂ)) := by
    funext x
    cases x with
    | inl f => rfl
    | inr g =>
      change (∑ j, c j * read D (transport D g) (b j)) = distribution _ _ g
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [read_transport, hb, mul_comm (ev g (z j)), mul_assoc]
  rw [← interpolates_equiv_iff e, hr, hv, interpolates_mul_units_iff]

variable [DecidableEq I] {z : J → Points d} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) [∀ i, Fact (¬ IsSquare (d i))]
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (d i))) (L : I → ℂ) (t : I → ℝˣ)

theorem lifted_orbital_iff (hinj : Function.Injective z) {S : Set (Points d)}
    (hS : ∀ y ∈ S, ∀ i, (y i).val.val.im ≠ 0) (p : J → (I → Bool) → ℂ)
    (O : (I → groupTests) → S → ℂ) (σ : S → ∀ i, P i)
    (hσ : ∀ r, project D (σ r) = r.val) (hb : ∀ j, project D (b j) = z j)
    (ho : ∀ f r, O f r = regular μ dt L t S f r * (weight D (σ r) : ℂ)) :
    Interpolates (liftedRows D O σ) (liftedValues D (orbitalSum hz A p) b c) ↔
      p = weights hz A (factors μ dt L t) (fun j => c j * (weight D (b j) : ℂ)) ∧
      ∀ j, c j ≠ 0 → z j ∈ closure S := by
  rw [lifted_iff D _ b c _ _ σ hσ hb ho, orbital_iff hz A μ dt L t hinj S hS]
  simp only [ne_eq, mul_eq_zero, Units.ne_zero, or_false]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
