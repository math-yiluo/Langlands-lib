import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.Tempered.ExponentialSupportStatement

/-! # Principal torus and Whittaker phase for the signed twist -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace GeneralLinear HarmonicAnalysis Whittaker
open scoped _root_.Topology
universe f e

/-- On the ambient general linear group the principal torus is fixed by
signed inverse transpose. It preserves the two triangular factors and
acts on the trace Whittaker phase by inverse square scaling. -/
def SignedDirectionsStatement : Prop :=
  ∀ {F : Type f} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    {E : Type e} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E]
    [IsUltrametricDist E] [NonarchimedeanAddGroup E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ψ : UnitaryAdditiveCharacter F),
    let G := GeneralLinear (n+1) E
    let U := upperUnipotent (n+1) E
    let Q := lowerTriangularSubgroup (n+1) E
    let χ := standardCharacter (ψ.tracePullback (E := E)) n
    let θ := glTwist σ (n+1) hσ
    IsClosed (U : Set G) ∧ IsClosed (Q : Set G) ∧ IsLocallyConstant χ ∧
    (∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u) ∧ (∀ g ∈ Q, θ g ∈ Q) ∧
    ∃ a : Fˣ →* G, (∀ t, θ (a t) = a t) ∧
      (∀ (t : Fˣ) (X : Matrix (Fin (n+1)) (Fin (n+1)) E) i j,
        ((a t).val * X * ((a t)⁻¹).val) i j =
          ((t ^ (2 * i.val) / t ^ (2 * j.val) : Fˣ) : F) • X i j) ∧
      ∀ᶠ X : Matrix (Fin (n+1)) (Fin (n+1)) E in 𝓝 0,
        ∀ g : G, g.val = exp X → ∀ t : Fˣ,
          let z := a t * g * (a t)⁻¹
          (z ∈ U ↔ ∀ i j, j ≤ i → X i j = 0) ∧ (z ∈ Q ↔ ∀ i j, i < j → X i j = 0) ∧
          ∀ u : U, z = u.val → χ u = Circle.toUnits (ψ
            ((((t ^ 2)⁻¹ : Fˣ) : F) * Algebra.trace F E (∑ i : Fin n, X i.castSucc i.succ)))

end Langlands.Endoscopy.Generic
