import Langlands.Endoscopy.Tempered.MinimalKottwitzStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

/-- The numerical Weil data for trace pairings when the source has at
    least three dimensions per toral coordinate. -/
def MatrixWeilDataStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ),
    ∀ {V V' V₁ V₂ : Type}
      [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V]
      [TopologicalSpace V] [IsModuleTopology F.Carrier V]
      [AddCommGroup V'] [Module F.Carrier V'] [FiniteDimensional F.Carrier V']
      [TopologicalSpace V'] [IsModuleTopology F.Carrier V']
      [AddCommGroup V₁] [Module F.Carrier V₁] [FiniteDimensional F.Carrier V₁]
      [TopologicalSpace V₁] [IsModuleTopology F.Carrier V₁]
      [AddCommGroup V₂] [Module F.Carrier V₂] [FiniteDimensional F.Carrier V₂]
      [TopologicalSpace V₂] [IsModuleTopology F.Carrier V₂]
      (β : LinearMap.BilinForm F.Carrier V) (β' : LinearMap.BilinForm F.Carrier V')
      (β₁ : LinearMap.BilinForm F.Carrier V₁) (β₂ : LinearMap.BilinForm F.Carrier V₂)
      (C C₁ C₂ : CartanLines F.Carrier), Endoscopic C C₁ C₂ →
      MatrixTrace β C → MatrixTrace β₁ C₁ → MatrixTrace β₂ C₂ →
      ∀ e : V' ≃ₗ[F.Carrier] V₁ × V₂,
      (∀ x y, β' x y = β₁ (e x).1 (e y).1 + β₂ (e x).2 (e y).2) →
      3 * (C.trivial + C.quadratic + C.middle) ≤ Module.finrank F.Carrier V →
      ∀ Δw Δspl : ℂ, Δspl ≠ 0 →
      Δw = tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂) * Δspl →
      ∃ D : WeilData ψ β β', D.Kottwitz ∧ D.Δw = Δw ∧ D.Δs = Δspl ∧ D.Δopp = Δspl ∧
        (D.εT ψ : ℂ) = tateProduct T ψ μ C ∧
        (D.εT' ψ : ℂ) = tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂ ∧
        D.εS = D.εT' ∧ D.Q = D.q ∧ D.Q' = D.q' ∧ OppositeIsotropic D.Q'

end Langlands.Endoscopy.Tempered
