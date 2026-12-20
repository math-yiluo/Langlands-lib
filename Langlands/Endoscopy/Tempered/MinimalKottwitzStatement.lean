import Langlands.Endoscopy.Tempered.WeilData
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.EvenTraceStatement
import Langlands.Endoscopy.Tempered.UnitaryTraceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

/-- Matrix trace forms and their lists of toral coefficients. -/
inductive MatrixTrace {F : Type} [Field F] : ∀ {V : Type} [AddCommGroup V] [Module F V],
    LinearMap.BilinForm F V → CartanLines F → Prop where
  | split (b : SplitBC.Family) (n : ℕ) :
      MatrixTrace (SplitBC.lieTrace b n F) (.split n)
  | even (m : ℕ) (d : Fˣ) :
      MatrixTrace (EvenOrthogonal.lieTrace m d) (.evenSO m d)
  | unitary (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
      MatrixTrace (UnitaryRegular.lieTrace a n) (.unitary n a)

/-- Complementary subspaces on which the quadratic form vanishes. -/
inductive OppositeIsotropic {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) : Prop where
  | mk {U W : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (e : (U × W) ≃ₗ[F] V) (hu : ∀ u, q (e (u,0)) = 0) (hw : ∀ w, q (e (0,w)) = 0) :
      OppositeIsotropic q

/-- The two root-space index identities from the D.5 comparison when the
    endoscopic maximal torus is minimal and its root form is hyperbolic. -/
def MinimalKottwitzStatement : Prop :=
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
      ∀ e : V' ≃ₜ+ V₁ × V₂, (∀ x, β' x x = β₁ (e x).1 (e x).1 + β₂ (e x).2 (e x).2) →
      ∀ D : WeilData ψ β β',
      (D.εT ψ : ℂ) = tateProduct T ψ μ C →
      (D.εT' ψ : ℂ) = tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂ →
      D.Δs = D.Δopp →
      (fourierTransferFactor ψ β β' * normalizedNilpotentFactor D.Δw D.Δopp 1 = 1) ∧
      (D.Kottwitz ↔ weilIndex (fun x => ψ.complex (D.Q' x)) = (D.εS ψ : ℂ) / (D.εT' ψ : ℂ)) ∧
      (D.εS ψ = D.εT' ψ → OppositeIsotropic D.Q' → D.Kottwitz)

end Langlands.Endoscopy.Tempered
