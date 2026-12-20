import Langlands.Endoscopy.Generic.CompactFiber
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic

/-! # Twisted descent for the signed inverse transpose -/

noncomputable section
open MeasureTheory Topology
namespace Langlands.Endoscopy.Generic
open Shimura.KottwitzDual
open scoped _root_.Matrix
universe h

/-- The adjoint whose composition with inversion gives the signed twist. -/
def signedAdjoint {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) : Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) E where
  toFun X := signedAntidiagonal n E * (σ.mapMatrix X)ᵀ * (signedAntidiagonal n E)ᵀ
  map_add' X Y := by rw [map_add, Matrix.transpose_add, mul_add, add_mul]
  map_smul' a X := by rw [map_smul, Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]; rfl

/-- The signed general linear twist admits twisted descent on an invariant
clopen neighborhood of the unipotent locus in the full fixed group. -/
def SignedDescentStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [NormedField E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ),
    let G := GeneralLinear n E
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let θ := glTwist σ n hσ
    ∀ {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
      [MeasurableSpace H] [BorelSpace H]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
      (ι : H →* G), IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
      let d := Module.finrank F (LinearMap.ker (signedAdjoint σ n - LinearMap.id))
      let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ d
      ∃ V : Set H, IsClopen V ∧ (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) ∧ 1 ∈ V ∧
        (∀ m, IsNilpotent ((ι m).val - 1) → m ∈ V) ∧
        ∃ P, IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P

end Langlands.Endoscopy.Generic
