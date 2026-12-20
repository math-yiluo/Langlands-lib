import Langlands.Endoscopy.Weighted.StandardBound

/-! # Standard weighted Lie comparison with the Laurent series field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard GeometricLie

universe i x y g u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

attribute [local instance] LocalField.Laurent.valuativeRel

/-- For fixed root induction and induced diagram, compare all regular parameters
over the given field with the integral ones over its Laurent series counterpart. -/
def StandardChangeStatement {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    (X : E.LocalData A π e) : Prop :=
  X.U.Normalized → (∀ i, (X.Ui i).Normalized) →
    standardBound (Module.finrank ℤ D.X) Γ < ringChar (LocalField.ResidueField F) →
    LeviDirections σ M → E.HasChamber →
    ∃ Y : E.LocalData A (ComparisonFields.laurent π).other e,
      Y.U.Normalized ∧ (∀ i, (Y.Ui i).Normalized) ∧
      ((∀ b, X.Equation b) ↔
        ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other ρ S, Y.Equation c.val)

/-- Apply the positive characteristic theorem to the particular normalized
families supplied by the comparison. -/
theorem StandardChangeStatement.of_positive
    {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    {X : E.LocalData A π e} (h : StandardChangeStatement X)
    (hX : X.U.Normalized) (hXi : ∀ i, (X.Ui i).Normalized)
    (hp : standardBound (Module.finrank ℤ D.X) Γ < ringChar (LocalField.ResidueField F))
    (hd : LeviDirections σ M) (hc : E.HasChamber) (he : InvariantFrame σ e)
    (hs : ∀ Y : E.LocalData A (ComparisonFields.laurent π).other e, ∀ p : ℕ,
      ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
      StandardLocalIdentity Y p) :
    ∀ b, X.Equation b := by
  obtain ⟨Y, hY, hYi, hiff⟩ := h hX hXi hp hd hc
  obtain ⟨hchar, hprime⟩ := ComparisonFields.laurent_char (LocalField.ResidueField F)
  let : Fact (ringChar (LocalField.ResidueField F)).Prime := ⟨hprime⟩
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← hchar]
    infer_instance
  obtain ⟨hg, hΓ⟩ := standardBound_spec hprime hp
  exact hiff.mpr (hs Y (ringChar (LocalField.ResidueField F)) (hg.weyl_order le_rfl σ)
    hΓ hc he hY hYi)

end Langlands.Endoscopy.Weighted
