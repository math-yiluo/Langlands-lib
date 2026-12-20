import Langlands.Endoscopy.Weighted.StandardChange
import Langlands.Endoscopy.Weighted.LocalModel

/-! # A uniform bound for transfer from the positive characteristic assertion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard GeometricLie

universe i x y g r u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- A cutoff depending only on the rank bound and the chosen splitting quotient. -/
def standardBound (N : ℕ) (Γ : Type*) [Group Γ] [Finite Γ] : ℕ :=
  (standard_prime_bound N Γ).choose

theorem standardBound_spec {N p : ℕ} {Γ : Type*} [Group Γ] [Finite Γ]
    (hp : p.Prime) (h : standardBound N Γ < p) :
    WaldspurgerGood N p ∧ ¬ p ∣ Nat.card Γ :=
  (standard_prime_bound N Γ).choose_spec p hp h

namespace RootInduction

variable {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {N : ℕ}
  {E : RootInduction ρ σ S M} {A : InducedDiagram E}

/-- The source construction needs the geometric inputs on the ordinary pair
and on every reachable row, and the inducing character on the ordinary pair. -/
structure PositiveModels (A : InducedDiagram E) (π : UnramifiedQuotient F Γ)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop where
  ordinary : LocalModelInputs π σ M e p
  induced (i : E.Row) : LocalModelInputs π (A i).η (A i).T ((A i).frame e) p
  character (C : LocalLevi π σ M) (U : LocalLieFamily C e) : InducedCharacterStatement E U

namespace LocalData

variable (X : E.LocalData A π e)

/-- Construct the required normalized source over a prescribed comparison field
and apply the integral positive characteristic assertion there. -/
theorem of_positive_models (R : ComparisonFields k π L)
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,r,v,u,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    (hT : ToralIntegralStatement.{u})
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hΓ : ¬ ringChar k ∣ Nat.card Γ) (hd : LeviDirections σ M)
    (hc : E.HasChamber) (he : InvariantFrame σ e)
    [CharP L (ringChar k)]
    (hm : ∀ p : ℕ, ∀ [Fact p.Prime] [CharP L p], PositiveModels A R.other e p)
    (hs : ∀ Y : E.LocalData A R.other e, ∀ p : ℕ, ∀ [Fact p.Prime] [CharP L p],
      StandardLocalIdentity Y p) :
    ∀ b, X.Equation b := by
  let : Fact (ringChar k).Prime := ⟨hg.1⟩
  have m := hm (ringChar k)
  obtain ⟨Y, hY, hYi⟩ := E.normalized_data A (hg.weyl_order hr σ) hΓ hd hc
    m.ordinary m.induced m.character
  exact X.of_positive R Y H hF hL hT hX hXi hY hYi hg hr hΓ hc he (hs Y)

attribute [local instance] LocalField.Laurent.valuativeRel

/-- The Laurent series specialization for any local target, at all regular
parameters. The bound depends only on the rank and the splitting quotient. -/
theorem of_laurent_large
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,u,u,u,w})
    (hF : OrdinaryKernelStatement.{u}) (hT : ToralIntegralStatement.{u})
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hp : standardBound (Module.finrank ℤ D.X) Γ < ringChar (LocalField.ResidueField F))
    (hd : LeviDirections σ M) (hc : E.HasChamber) (he : InvariantFrame σ e)
    (hm : ∀ p : ℕ, ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
      PositiveModels A (ComparisonFields.laurent π).other e p)
    (hs : ∀ Y : E.LocalData A (ComparisonFields.laurent π).other e, ∀ p : ℕ,
      ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
      StandardLocalIdentity Y p) :
    ∀ b, X.Equation b := by
  obtain ⟨hchar, hprime⟩ := ComparisonFields.laurent_char (LocalField.ResidueField F)
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← hchar]
    infer_instance
  obtain ⟨hg, hΓ⟩ := standardBound_spec hprime hp
  exact X.of_positive_models (ComparisonFields.laurent π) H hF hF hT hX hXi hg le_rfl
    hΓ hd hc he hm hs

end LocalData
end RootInduction
end Langlands.Endoscopy.Weighted
