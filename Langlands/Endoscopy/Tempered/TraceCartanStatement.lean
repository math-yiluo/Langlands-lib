import Langlands.Endoscopy.Tempered.ClassicalTateStatement
import Langlands.Endoscopy.Tempered.TriangularWeilStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

namespace TraceCartan
variable {F : Type} [Field F]

abbrev Extension (a : Fˣ) := QuadraticAlgebra F (a : F) 0
abbrev TraceZero (a : Fˣ) := LinearMap.ker (Algebra.trace F (Extension a))

/-- Plain, quadratic extension, orthogonal trace-zero and unitary middle coordinates. -/
abbrev Blocks (a : Fˣ) (s k z m : ℕ) :=
  (Fin s → F) × (Fin k → Extension a) × (Fin z → TraceZero a) × (Fin m → TraceZero a)

/-- Restriction of the trace pairing to the indicated toral blocks. -/
def pairing (a : Fˣ) {s k z m : ℕ} (x y : Blocks a s k z m) : F :=
  2 * (∑ i, x.1 i * y.1 i) +
    (∑ i, Algebra.trace F (Extension a) (x.2.1 i * y.2.1 i)) +
    (∑ i, Algebra.trace F (Extension a) ((x.2.2.1 i).val * (y.2.2.1 i).val)) +
    (∑ i, Algebra.trace F (Extension a) ((x.2.2.2 i).val * (y.2.2.2 i).val)) / 2

/-- A triangular decomposition with the trace pairing on the first summand. -/
inductive Realizes {V : Type} [AddCommGroup V] [Module F V] (β : LinearMap.BilinForm F V) :
    CartanLines F → Prop where
  | blocks {U W : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (a : Fˣ) (s k z m : ℕ) (e : (Blocks a s k z m × U × W) ≃ₗ[F] V)
      (symm : β.IsSymm) (sep : β.SeparatingLeft)
      (upper : ∀ u t y, β (e (0,u,0)) (e (t,y,0)) = 0)
      (lower : ∀ w t r, β (e (0,0,w)) (e (t,0,r)) = 0)
      (torus : ∀ x y, β (e (x,0,0)) (e (y,0,0)) = pairing a x y) :
      Realizes β ⟨s + k, k + z, m, a⟩

end TraceCartan
open TraceCartan

/-- Transfer for trace pairings, with the normalized factor at the regular orbit. -/
def TraceCartanStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ),
    (∀ {V : Type} [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V]
      [TopologicalSpace V] [IsModuleTopology F.Carrier V]
      (β : LinearMap.BilinForm F.Carrier V) (C : CartanLines F.Carrier), Realizes β C →
      weilIndex (halfDiagonal ψ β) = gammaProduct ψ C) ∧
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
      Realizes β C → Realizes β₁ C₁ → Realizes β₂ C₂ →
      ∀ e : V' ≃ₜ+ V₁ × V₂, (∀ x, β' x x = β₁ (e x).1 (e x).1 + β₂ (e x).2 (e x).2) →
      ∀ Δw Δopp : ℂ, Δopp ≠ 0 →
      Δw = tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂) * Δopp →
      fourierTransferFactor ψ β β' * normalizedNilpotentFactor Δw Δopp 1 = 1

end Langlands.Endoscopy.Tempered
