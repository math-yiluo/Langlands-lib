import Langlands.Endoscopy.Weighted.RaoOrbit
import Langlands.Endoscopy.Weighted.RaoDensity

/-! # Relative invariance of the square root density -/

noncomputable section
open Classical MeasureTheory Langlands.LocalField
open scoped Matrix

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : MeasurableSpace F := borel F

/-- Matrix conditions for the transformation of the density. The linear map
and the matrix act in the direction of right conjugation. -/
def RaoLinearAction {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] {Y : Type z} (C : TwistedSpace M Y)
    (Q : Subgroup M) (hQ : IsClosed (Q : Set M))
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {α : Type} [Fintype α] (O : Set (α → F)) (P : MvPolynomial α F) (ξ : (α → F) → Y) : Prop :=
  letI : LocallyCompactSpace Q := hQ.locallyCompactSpace
  ∃ (ι : Type) (_ : Fintype ι) (b : (α → F) → Matrix ι ι F),
    (∀ x ∈ O, (b x).det = MvPolynomial.eval x P) ∧
    ∀ q : Q, ∃ (T : (α → F) ≃ₗ[F] (α → F)) (W : Matrix ι ι F),
      T '' O = O ∧ (∀ x ∈ O, ξ (T x) = C.conj q.val (ξ x)) ∧
      (∀ x ∈ O, Wᵀ * b (T x) * W = b x) ∧
      (Measure.modularCharacter q : ℝ) * residueNormalizedAbsoluteValue F (LinearMap.det T.toLinearMap) =
        residueNormalizedAbsoluteValue F W.det

/-- The density is locally finite and nonzero, and the indicated matrix
action induces the modular transformation law on the twisted space. -/
def RaoCovarianceStatement : Prop :=
  ∀ {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M]
    {Y : Type z} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (C : TwistedSpace M Y), C.IsTopological → ∀ (Q : Subgroup M) (hQ : IsClosed (Q : Set M))
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {α : Type} [Fintype α] (dx : Measure (α → F)) [dx.IsAddHaarMeasure]
    (O : Set (α → F)) (P : MvPolynomial α F) (ξ : (α → F) → Y),
    IsOpen O → (∃ x ∈ O, MvPolynomial.eval x P ≠ 0) → Measurable ξ →
    RaoLinearAction C Q hQ O P ξ →
    let ν := dx.withDensity (raoDensity O P)
    SigmaFinite ν ∧ IsFiniteMeasureOnCompacts ν ∧ ν ≠ 0 ∧ (∀ᵐ x ∂ν, x ∈ O) ∧
      OrbitCovariance C Q hQ (ν.map ξ)

end Langlands.Endoscopy.Weighted.Unramified
