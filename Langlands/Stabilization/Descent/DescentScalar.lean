import Langlands.Stabilization.Descent.DescentIndividual
import Langlands.Stabilization.Descent.DescentXi
import Langlands.Stabilization.Descent.DescentXiLift
import Langlands.Stabilization.Coefficient.Comparison

/-! # Coefficient and component factors for one admissible triple -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentRefinement DescentAssembly DescentIndividual
open Endoscopy.TwistedConjugacy
open scoped Classical

universe u v w z

namespace DescentScalar

/-- The determinant, two ordinary Tamagawa numbers and two component
orders entering the coefficient on p. 830. -/
structure Numbers where
  det : ℚ
  ambient : ℚ
  child : ℚ
  quotient : ℕ
  overlap : ℕ

def Numbers.constant (a : Numbers) (vol : ℝ) : ℝ :=
  Tamagawa.descentConstant a.det a.ambient vol a.quotient a.overlap

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (E : Expansion.{u} F V)

/-- For the principal term the two groups coincide. -/
def numbers (τ₀ : ℚ) : E.Index → Numbers
  | .inl j =>
    let A := (E.family.term j).globalData
    let D := (E.family.datum j).datum
    ⟨Coefficient.j A, A.G.tau, A.H.tau, Coefficient.componentOrder (Coefficient.centralQuotient D),
      Coefficient.componentOrder (Coefficient.overlap D)⟩
  | .inr _ => ⟨1, τ₀, τ₀, 1, 1⟩

def Regular (τ₀ : ℚ) : E.Index → Prop
  | .inl j => (E.S.input E.i).X.base.L.IsReductiveModel ∧
      Coefficient.HasDiagonalCartan (E.family.datum j).datum.dual
  | .inr _ => τ₀ ≠ 0

/-- The two readings of the auxiliary formula after unfolding the
central integral. Both use the same component-free value `b`. -/
def LiftComparison {Γ Q : Type} [Group Γ] [Group Q] [MulDistribMulAction Γ Q]
    (m : ℕ) (b value : ℂ) : Prop :=
  ∀ {U Q₁ C X : Type} [Group U] [Group Q₁] [CommGroup C]
    [MulDistribMulAction Γ U] [MulDistribMulAction Γ C] [MulDistribMulAction Γ Q₁]
    [MulAction Γ X] [MulAction U X] [MulAction C X] [SMulCommClass U C X]
    (T : DescentXiLift Γ U Q Q₁ C X),
    let k := Nat.card T.stableFix
    let l := Nat.card (fixedGroup Γ Q₁)
    k * l = m ∧
    (k : ℂ)⁻¹ * (l : ℂ)⁻¹ * b = (m : ℂ)⁻¹ * b ∧
    (k : ℂ)⁻¹ * l * b = (l : ℂ)^2 * ((m : ℂ)⁻¹ * b) ∧
    (value = (k : ℂ)⁻¹ * l * b ↔ k = 1 ∨ b = 0)

end DescentScalar

open DescentScalar

/-- MW VII.5.8 with a common covering identity. Tracks the component
power in the existing auxiliary distribution through the actual weighted
term of VII.5.3. -/
def DescentScalarStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (τ₀ : ℚ) (j : E.Index), Regular E τ₀ j →
      let a := numbers E τ₀ j
      a.child ≠ 0 ∧
      coefficient E j * Nat.card (E.outer j) =
        a.det⁻¹ * a.ambient * a.child⁻¹ * (a.quotient : ℚ)⁻¹ * a.overlap) ∧
  (DescentComponentsStatement → DescentFixedStatement → DescentXiStatement.{u} →
    DescentXiLiftStatement →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      (E : Expansion.{u} F V) (L : E.Torus) (p : Pair E.C) (t : L.Triple p)
      (f : (E.S.input E.i).ordinary.Q)
      {P : DescentPlaces F} {R : Finset P.D.Y} (Y : Family.{v,w} P V R) (h : Y.H)
      {M : Nonstandard.Presentations.{z}} (r : M.Row V) (vol : ℝ),
      let j := L.q t.1
      let q := t.2.val
      let D := E.D (E.child j) q.classOf
      let K := E.H (E.child j).val
      let g := transfer E j f
      let a := numbers E D.model.ambient.tau j
      let m := Nat.card (K.fix q)
      let b := (↑((a.child : ℝ) * vol⁻¹) : ℂ) * r.second
      Regular E D.model.ambient.tau j →
      a.child = D.model.ambient.tau →
      Y.C = a.constant vol →
      Nonempty ((E.B j).central q.mu ≃ (Y.o h).weyl) →
      (D.model.central.tau : ℂ)⁻¹ * D.stableUnipotent ((E.S.input (E.child j).val).stable.classOf g
        |> D.descent) = (vol : ℂ)⁻¹ * r.second →
      ∀ {I G : Type} [Group I] [Group G]
        [MulDistribMulAction (absoluteGaloisGroup F) I] [MulDistribMulAction (absoluteGaloisGroup F) G]
        {U : DescentInclusion (absoluteGaloisGroup F) I G}
        (C : DescentComponents U) (_ : DescentFixed.Diagram K q C)
        (_ : DescentXi.Projection (A := E.S.input (E.child j).val) D.epsilon C.Q),
        E.values j q.classOf g = (m : ℂ)^2 * ((m : ℂ)⁻¹ * b) ∧
        (E.values j q.classOf g = (m : ℂ)⁻¹ * b ↔ m = 1 ∨ b = 0) ∧
        LiftComparison (Γ := absoluteGaloisGroup F) (Q := C.Q) m b (E.values j q.classOf g) ∧
        L.contribution p t f = (m : ℂ)^2 * ((Y.C : ℂ) * Nat.card (Y.o h).weyl * r.second) ∧
        (m = 1 ∨ b = 0 → Factors Y h r L p t f))

end Langlands.Stabilization.Descent
