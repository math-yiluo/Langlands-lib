import Langlands.Stabilization.Descent.DescentCharacterFibre
import Langlands.Stabilization.Descent.DescentReduction
import Langlands.Stabilization.Descent.DescentEvaluation

/-! # The two auxiliary average formulas for presented descent data -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Global GeometricCoefficients Filter
open DescentFibre DescentCharacterFibre DescentDiagram DescentParameters
open scoped Classical RestrictedProduct

universe v w

namespace DescentPresented

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
  {R : DescentChart X.L} [IsTopologicalGroup R.A]
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
  {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
  {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}

/-- Classes of presented data in one common diagram. -/
abbrev Classes (_M : Model X V R P π s₀) := Quot (@related F _ _ X V R S _ π s₀)

/-- The homogeneous subgroup determined by the two projections and inertia maps. -/
def homogeneousGroup (E : Edges M σ) : Subgroup R.Parameters :=
  homogeneous E.p₁ E.p₂ E.r (fun v => (E.φ v).range)

/-- Exactness, comparison of transfers and pairings used for the implication
from a nonzero average to an element of the presented parameter fibre. -/
def Inputs (E : Edges M σ) {D : Type} {B : Tests.{v,w}} (Y : D → DescentTerm B)
    {I : Type} [Group I] [TopologicalSpace I] (ωI ωH : I →* ℂˣ) (N H : Subgroup I) : Prop :=
  (∀ x ∈ N, ωI x = ωH x) ∧ IsOpen ((N ⊔ H : Subgroup I) : Set I) ∧
  ∃ (D₀ : Type) (_ : CommGroup D₀) (_ : Fintype D₀) (e : D ≃ D₀)
    (G : Place F → Type) (_ : ∀ v, CommGroup (G v)) (_ : ∀ v, TopologicalSpace (G v))
    (K : ∀ v, Subgroup (G v)) (T : Outside V → Type) (_ : ∀ v, CommGroup (T v))
    (_ : ∀ v, TopologicalSpace (T v)) (_ : ∀ v, IsTopologicalGroup (T v))
    (Q₁ Q₂ Q : Type) (_ : CommGroup Q₁) (_ : CommGroup Q₂) (_ : CommGroup Q)
    (_ : TopologicalSpace Q₁) (_ : TopologicalSpace Q₂) (_ : TopologicalSpace Q)
    (_ : IsTopologicalGroup Q₁) (_ : IsTopologicalGroup Q₂) (_ : IsTopologicalGroup Q)
    (_ : SigmaCompactSpace (Q₁ × Q₂ × (∀ v, T v))) (_ : T2Space Q) (_ : BaireSpace Q)
    (b : (Πʳ v, [G v, K v]) →* Q₂) (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, T v) →ₜ* Q)
    (dual : R.Parameters ≃* (Q →ₜ* ℂˣ)) (d₁ : fixed σ →* (Q₁ →* ℂˣ))
    (d₂ : ∀ v, E.H →* (G v →* ℂˣ)) (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ),
    Continuous b ∧ Function.Surjective b ∧ Function.Injective d₁ ∧
    (∀ v (a : X.base.W → R.T) (ha : R.localClass X.base.localization a ∈ E.H),
      d₂ v ⟨_,ha⟩ = 1 → ∃ y : R.T, R.p y = 1 ∧ ∀ w,
        a (X.base.localization v w) = y * (R.σ (X.base.localization v w) y)⁻¹) ∧
    (∀ z x, dual z (q₁ x) = d₁ (E.p₁ z) x) ∧
    (∀ z v x, dual z (q₂ (b (RestrictedProduct.mulSingle K v x))) = d₂ v (E.p₂ z) x) ∧
    (∀ z v, E.r v z ∈ (E.φ v).range ↔ ∀ x, dual z (q₃ (Pi.mulSingle v x)) = 1) ∧
    ω₁.toMonoidHom = d₁ E.s ∧ (∀ v x, ω₂ (b (RestrictedProduct.mulSingle K v x)) = d₂ v E.a x) ∧
    ∃ (Z : DescentDiagram Q₁ Q₂ (∀ v, T v)) (Y₀ : Type) (cls : Y₀ → D₀)
      (triple : Y₀ → Q₁ × Q₂ × (∀ v, T v)) (r : D → Y₀) (W : Type) (base : DescentTerm B),
      Z.ExactDescent q₁ q₂ q₃ cls triple ∧ IsOpen (imageGroup q₁ q₂ q₃ : Set Q) ∧
      (∀ d, cls (r d) = e d) ∧ base.M.Determines ∧
      (ωI = ωH → Z.Compatible ω₁ ω₂ 1 ∧ ∃ c : ∀ d, (Y d).Comparison W base,
        (∀ d, ω₁ (triple (r d)).1 = (c d).i * (c d).outside.i) ∧
        (∀ d, ω₂ (triple (r d)).2.1 = (c d).g * (c d).outside.g))

end DescentPresented

open DescentPresented

/-- VII.7.1–2 on the presented classes with the three character tests of VII.7.9.
For an empty rational fibre the input from VII.6.9 suffices on its own. -/
def DescentPresentedStatement : Prop :=
  DescentReductionStatement.{0,v,w,0} → DescentEvaluationStatement.{v,w} →
  DescentGermStatement.{0} → DescentRowsStatement.{v,w} → DescentLimitStatement.{0,0} →
  DescentInvariantStatement.{0,v,w} → DescentSpecializationStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (p : Classes M → R.Parameters), Function.Injective p → E.Tests p →
    (∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a) →
    (∀ j : Classes M, ∃ e : homogeneousGroup E ≃ Classes M, ∀ t, p (e t) = t.val * p j) ∧
    ∀ (D : Type) [Fintype D] {B : Tests.{v,w}} (Y : D → DescentTerm B)
      {I : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I]
      (ωI ωH : I →* ℂˣ) (N H : Subgroup I)
      (U : Finset (Place F) → D → Type) [∀ W d, Group (U W d)] [∀ W d, Fintype (U W d)]
      (L : ∀ W d, DescentAuxiliary (Y d) ωI ωH N H (U W d)),
    (Nonempty D → Inputs E Y ωI ωH N H) →
    let a := fun W d => (L W d).summand
    (∀ W, descentAverage (a W) ≠ 0 → ωI = ωH ∧ Nonempty (Classes M)) ∧
    (IsEmpty (Classes M) → ∀ W, descentAverage (a W) = 0) ∧
    ∀ [Fintype (Classes M)] {B₀ : Tests.{v,w}} (m : Matching B₀ B)
      (T₀ : B₀.Q →ₗ[ℂ] B.Q) (f₀ : B₀.Test), m.IsTransfer T₀ → m.Determines →
    ∀ {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))
      (ω : (Πʳ v, [G v, K v]) →* ℂˣ) (h : Finset (Place F) → D → Πʳ v, [G v, K v])
      (s : ∀ W d, U W d → Πʳ v, [G v, K v]) (δ : Classes M → ℂˣ)
      (δ' : ∀ W d, U W d → Classes M → ℂˣ),
    (IsEmpty D → ∑ j, (δ j : ℂ) = 0) →
    (Nonempty (Classes M) → ∀ᶠ W in atTop, ∀ d u,
      ωI ((L W d).rep u) = ω (s W d u) ∧ (Y d).weight = ω (h W d) ∧
      DescentEvaluation.Comparison V K ω (s W d u) (h W d)
        ((L W d).aux u) m (Y d).f f₀ δ (δ' W d u)) →
    ∀ᶠ W in atTop, (∑ j, (δ j : ℂ)) • T₀ (B₀.classOf f₀) =
      ((Nat.card (homogeneousGroup E) : ℂ) / Nat.card D) • descentAverage (a W)

end Langlands.Stabilization.Descent
