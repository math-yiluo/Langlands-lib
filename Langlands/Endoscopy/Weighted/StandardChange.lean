import Langlands.Endoscopy.Weighted.StandardLocalTransfer
import Langlands.Endoscopy.Weighted.StandardLocal
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.GoodPrimeProof

/-! # Change of characteristic for the local standard identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard GeometricLie

universe i x y g r u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {N p : ℕ}

/-- The Weyl group condition in the local standard identity. -/
theorem WaldspurgerGood.weyl_order (hg : WaldspurgerGood N p)
    (hr : Module.finrank ℤ D.X ≤ N) (ρ : Γ →* D.datum.Aut) :
    ¬ p ∣ Nat.card D.datum.weylGroup :=
  fun hd => hg.groupGoodAt hr ρ (dvd_mul_of_dvd_left hd _)

/-- If the quotient acts faithfully on the two lattices together, no
extra bound on its order is needed. -/
theorem WaldspurgerGood.splitting_order (hg : WaldspurgerGood N p)
    (hr : Module.finrank ℤ D.X ≤ N) (h : Function.Injective fun a => (ρ a, σ a)) :
    ¬ p ∣ Nat.card Γ := by
  let : Fact p.Prime := ⟨hg.1⟩
  intro hd
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  have he (τ : Γ →* D.datum.Aut) : τ a = τ 1 := by
    apply RootPairing.Equiv.weightHom_injective D.datum
    rw [map_one, map_one]
    apply lattice_eq_one_of_pow_prime hg.1 ((Nat.add_le_add_right hr 2).trans hg.2.1)
    rw [← map_pow, ← map_pow, ← ha, pow_orderOf_eq_one, map_one, map_one]
  have h1 : a = 1 := h (Prod.ext (he ρ) (he σ))
  exact hg.1.ne_one (ha.symm.trans (by rw [h1, orderOf_one]))

/-- Alternatively, fix the quotient and increase the bound. -/
theorem standard_prime_bound (N : ℕ) (Γ : Type*) [Group Γ] [Finite Γ] :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → C < p → WaldspurgerGood N p ∧ ¬ p ∣ Nat.card Γ := by
  obtain ⟨B, hB⟩ := waldspurgerGoodEventual N
  refine ⟨max B (Nat.card Γ), fun p hp h => ⟨hB p hp (lt_of_le_of_lt (le_max_left _ _) h), ?_⟩⟩
  exact Nat.not_dvd_of_pos_of_lt Nat.card_pos (lt_of_le_of_lt (le_max_right _ _) h)

theorem LocalLieFamily.Normalized.comparisonData {C : LocalLevi π σ M}
    {U : LocalLieFamily C e} (h : U.Normalized) : U.ComparisonData :=
  ⟨h.integral, h.standard, h.levi, weylUnitCentralizer _ C.P.toSplitPinning⟩

namespace RootInduction.LocalData

variable {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  (X : E.LocalData A π e)

/-- Keep the character of the original parameter when passing to the diagram. -/
def transferData :
    (E.diagram A).LocalData π e (fun i => (A i).frame e) E.inverseValue where
  image := E.image
  projects := E.projects
  C := X.C
  U := X.U
  character := X.character
  evaluates b z hz := (X.isCharacter b z hz).2
  Ci := X.Ci
  Ui := X.Ui

theorem transfer_good (h : X.U.Normalized) (hi : ∀ i, (X.Ui i).Normalized) :
    X.transferData.Good :=
  ⟨h.comparisonData, fun i => (hi i).comparisonData⟩

theorem change_iff (R : ComparisonFields k π L) (Y : E.LocalData A R.other e)
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,r,u,v,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    (hT : ToralIntegralStatement.{u}) (hT' : ToralIntegralStatement.{v})
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hY : Y.U.Normalized) (hYi : ∀ i, (Y.Ui i).Normalized)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    (∀ b, X.Equation b) ↔ ∀ c, Y.Equation c :=
  StandardDiagram.LocalData.all_iff R.first R.second H hF hL
    (X.transfer_good hX hXi) (Y.transfer_good hY hYi) hg hr hT hT'

/-- A positive characteristic source with the prescribed residual coordinates.
Only the target needs the support statement. -/
theorem of_positive (R : ComparisonFields k π L) (Y : E.LocalData A R.other e)
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,r,v,u,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    (hT : ToralIntegralStatement.{u})
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hY : Y.U.Normalized) (hYi : ∀ i, (Y.Ui i).Normalized)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hΓ : ¬ ringChar k ∣ Nat.card Γ) (hc : E.HasChamber) (he : InvariantFrame σ e)
    [CharP L (ringChar k)]
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime] [CharP L p], StandardLocalIdentity Y p) :
    ∀ b, X.Equation b := by
  let : Fact (ringChar k).Prime := ⟨hg.1⟩
  exact StandardDiagram.LocalData.all_of_integral R.second R.first H hL hF
    (Y.transfer_good hY hYi) (X.transfer_good hX hXi) hg hr hT
    (hs (ringChar k) (hg.weyl_order hr σ) hΓ hc he hY hYi)

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Apply the positive characteristic assertion over the Laurent series field
of the actual residue field of the given local field. -/
theorem of_laurent (Y : E.LocalData A (ComparisonFields.laurent π).other e)
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,u,u,u,w})
    (hF : OrdinaryKernelStatement.{u}) (hT : ToralIntegralStatement.{u})
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hY : Y.U.Normalized) (hYi : ∀ i, (Y.Ui i).Normalized)
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField F)))
    (hr : Module.finrank ℤ D.X ≤ N)
    (hΓ : ¬ ringChar (LocalField.ResidueField F) ∣ Nat.card Γ)
    (hc : E.HasChamber) (he : InvariantFrame σ e)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
      StandardLocalIdentity Y p) :
    ∀ b, X.Equation b := by
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← (ComparisonFields.laurent_char (LocalField.ResidueField F)).1]
    infer_instance
  exact X.of_positive (ComparisonFields.laurent π) Y H hF hF hT
    hX hXi hY hYi hg hr hΓ hc he hs

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
