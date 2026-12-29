import Langlands.Stabilization.Descent.DescentMass
import Langlands.Stabilization.Descent.DescentObstruction

/-! # Transfer sum and Tamagawa mass on the same descent row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Global GeometricCoefficients Filter TwistedElliptic
open DescentFibre DescentCharacterFibre DescentParameters DescentDiagram DescentPresented
open DescentUniform
open scoped Classical RestrictedProduct

universe u v w

namespace DescentEvaluated

variable {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
  {B : Tests.{v,w}} {D : Type} {U : Finset (Place F) → D → Type}
  [∀ W d, Group (U W d)] (Y : Row B D U)
  {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))
  (ω : (Πʳ v, [G v, K v]) →* ℂˣ) (b : Finset (Place F) → D → Πʳ v, [G v, K v])
  (s : ∀ W d, U W d → Πʳ v, [G v, K v])

/-- The two character identifications and the local transfer comparisons.
The latter are required only when both indexing sets are nonempty. -/
def Transfers {J : Type} (e : J ≃ Y.J) : Prop :=
  (∀ᶠ W in atTop, ∀ d u, Y.ω ((Y.L W d).rep u) = ω (s W d u) ∧
    (Y.Y d).weight = ω (b W d)) ∧
  (Nonempty J → Nonempty D →
    ∃ (B₀ : Tests.{v,w}) (m : Matching B₀ B) (T₀ : B₀.Q →ₗ[ℂ] B.Q) (f₀ : B₀.Test)
      (δ' : ∀ W d, U W d → J → ℂˣ),
      m.IsTransfer T₀ ∧ m.Determines ∧ Y.f = T₀ (B₀.classOf f₀) ∧
      ∀ᶠ W in atTop, ∀ d u, DescentEvaluation.Comparison V K ω (s W d u) (b W d)
        ((Y.L W d).aux u) m (Y.Y d).f f₀ (fun j => Y.δ (e j)) (δ' W d u))

/-- Present the row's parameters by a single fibre. Use the same three
maps for recovery of rational classes and the Tamagawa calculation. -/
def Realized (m : D → Volume.{u}) (C a : ℝ) : Prop :=
  IsTopologicalGroup Y.I ∧
  ∃ (X : Triplet F) (R : DescentChart X.L) (_ : IsTopologicalGroup R.A)
    (A H : Type) (_ : CommGroup A) (_ : Group H) (_ : TopologicalSpace H)
    (P : InertiaCover X.L A H) (S : Type) (_ : CommGroup S) (π : R.B →* S) (s₀ : S)
    (M : Model X V R P π s₀) (σ : X.base.W →* MulAut S)
    (E : Edges M σ) (p : Classes M → R.Parameters) (e : Classes M ≃ Y.J),
    Function.Injective p ∧ E.Tests p ∧
    (∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a) ∧
    Nonempty (Y.P ≃* homogeneousGroup E) ∧
    (Nonempty D → Inputs E Y.Y Y.ω Y.ωH Y.N Y.H) ∧ Transfers V Y K ω b s e ∧
  ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (L : CoeffComplex Γ)
    (_ : Subsingleton L.A) (_ : TopologicalSpace L.H0) (_ : IsTopologicalGroup L.H0)
    (T : Outside V → Type) (_ : ∀ v, CommGroup (T v)) (_ : ∀ v, TopologicalSpace (T v))
    (Q₁ Q₂ : Type) (_ : CommGroup Q₁) (_ : CommGroup Q₂)
    (_ : TopologicalSpace Q₁) (_ : TopologicalSpace Q₂)
    (q₁ : Q₁ →ₜ* L.H0) (q₂ : Q₂ →ₜ* L.H0) (q₃ : (∀ v, T v) →ₜ* L.H0)
    (dual : R.Parameters ≃* (L.H0 →ₜ* ℂˣ)) (Z : Type) (target : Place F → Set Z) (q : L.H0),
    DescentObstruction.Pairings E q₁ q₂ q₃ dual ∧
    DescentObstruction.Bounds V (imageGroup q₁ q₂ q₃) ∧
    (Nonempty ↥(DescentEmpty.fibre target) → Nonempty D) ∧
    (∀ j k, Nonempty (DescentRatio.Comparison q (dual (p j)) (dual (p k))
      (Y.δ (e j)) (Y.δ (e k)))) ∧
    (Nonempty (Classes M) → DescentObstruction.Recovery (D := L) V q₁ q₂ q₃ target q) ∧
    ∀ d, DescentMass.Inputs V q₁ q₂ q₃ D (m d) C a

end DescentEvaluated

/-- Both inputs to the common-place evaluation in VII.7.16 and the
character and local component identifications of VII.8.1. -/
def DescentEvaluatedStatement : Prop :=
  DescentReductionStatement.{0,v,w,0} → DescentEvaluationStatement.{v,w} →
  DescentGermStatement.{0} → DescentRowsStatement.{v,w} → DescentLimitStatement.{0,0} →
  DescentInvariantStatement.{0,v,w} → DescentSpecializationStatement →
  DescentPresentedStatement.{v,w} →
  DescentAnnihilatorStatement.{0,0} → DescentEmptyStatement.{0} →
  DescentRootsStatement.{0} → DescentRatioStatement.{0} → DescentAdjustmentStatement.{0,0} →
  DescentGaugeStatement.{0} → DescentWeylComparisonStatement.{0} → DescentPrimitiveStatement.{0} →
  DescentOrbitStatement.{0,0} → DescentObstructionStatement →
  TamagawaParameterCountStatement.{0,0} → TamagawaProductStatement.{0,0} →
  TamagawaQuotientStatement.{0,0} → TamagawaVolumeStatement.{0,0} → DescentMeasureStatement →
  TamagawaComparisonStatement.{0,u} → TamagawaIntersectionStatement.{0,u,0} →
  TamagawaIndexStatement.{0,u,0,0} → DescentMassStatement.{u,v,w} →
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F)),
    (∀ v, (Sum.inl v : Place F) ∈ V) →
  ∀ {B : Tests.{v,w}} {D : Type} [Fintype D] {U : Finset (Place F) → D → Type}
    [∀ W d, Group (U W d)] [∀ W d, Fintype (U W d)] (Y : Row B D U)
    {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))
    (ω : (Πʳ v, [G v, K v]) →* ℂˣ) (b : Finset (Place F) → D → Πʳ v, [G v, K v])
    (s : ∀ W d, U W d → Πʳ v, [G v, K v]) (m : D → Volume.{u}) (C a : ℝ),
    DescentEvaluated.Realized V Y K ω b s m C a →
    Y.First ∧ Y.Ratio C m ∧ (∀ d, a = ((m d).GV.index : ℝ)⁻¹) ∧
    (∀ᶠ W in atTop, ∀ d u, Y.weight W d u = ω (s W d u * b W d)) ∧
    (∀ d, (m d).τ ≠ 0) ∧
    (IsEmpty D → ∑ j, (Y.δ j : ℂ) = 0) ∧
    (∀ W, descentAverage (fun d => (Y.L W d).summand) ≠ 0 → Y.ω = Y.ωH ∧ Nonempty Y.J)

end Langlands.Stabilization.Descent
