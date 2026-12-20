import Langlands.Endoscopy.Tempered.MinimalKottwitzStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

/-- Construction of auxiliary Weil data for the D.5 calculation, using the
    half-trace forms on the orthogonal complements of the two toral spaces. -/
def TraceWeilDataStatement : Prop :=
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
      ∀ {S U W : Type}
        [AddCommGroup S] [Module F.Carrier S] [FiniteDimensional F.Carrier S]
        [AddCommGroup U] [Module F.Carrier U] [FiniteDimensional F.Carrier U]
        [AddCommGroup W] [Module F.Carrier W] [FiniteDimensional F.Carrier W]
        (z : (S × U × W) ≃ₗ[F.Carrier] V') (ι : S →ₗ[F.Carrier] V),
      (∀ u t y, β' (z (0,u,0)) (z (t,y,0)) = 0) →
      (∀ w t r, β' (z (0,0,w)) (z (t,0,r)) = 0) →
      (∀ s t, β (ι s) (ι t) = β' (z (s,0,0)) (z (t,0,0))) →
      ∀ Δw Δspl : ℂ, Δspl ≠ 0 →
      Δw = tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂) * Δspl →
      ∃ D : WeilData ψ β β', D.Kottwitz ∧ D.Δw = Δw ∧ D.Δs = Δspl ∧ D.Δopp = Δspl ∧
        (D.εT ψ : ℂ) = tateProduct T ψ μ C ∧
        (D.εT' ψ : ℂ) = tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂ ∧
        D.εS = D.εT' ∧ D.Q = D.q ∧ D.Q' = D.q' ∧ OppositeIsotropic D.Q' ∧
        ∀ t, (D.e (ι t)).1 = (D.e' (z (t,0,0))).1 ∧
          (D.e (ι t)).2 = 0 ∧ (D.e' (z (t,0,0))).2 = 0

end Langlands.Endoscopy.Tempered
