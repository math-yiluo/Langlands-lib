import Langlands.Endoscopy.TwistedGL.ArthurComparisonStatement
import Langlands.Endoscopy.TwistedGL.RecoverRowMatchStatement
import Langlands.Endoscopy.TwistedGL.RowNormalizationStatement

/-! # Comparison for an independently normalized twisted Levi isomorphism -/
noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 1700000 in
/-- The twisted value on the induced quotient exists uniquely. It equals
Arthur's descent for any Whittaker twist on the standard module. -/
def AgreesWithArthur (B D : BlockShape n) (J' J : Blocks.{u,max u v} 𝕋 B)
    (π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (b : BlockEquivalences 𝕋 B J' J) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let I := (induced 𝕋 D π s).representation
  let Y := (induced 𝕋 B J 0).representation
  let θ := glTwist c n hc
  let N := upperUnipotent n F.Carrier
  let χ := entrywiseCharacter ψ.complex n
  let H := IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b
  (∃ Ω : functionals N χ I, Nonempty (WhittakerTwist θ I Ω)) ∧
  (∃! V, H V) ∧ ∀ V, H V →
    ∀ (Ω : functionals N χ I) (T : WhittakerTwist θ I Ω),
      IsArthurDescent Y T V ∧ ∀ A, IsArthurDescent Y T A → V = A

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2700000 in
/-- The normalized comparison on strings with a twisted match of their
unitary row quotients, including the existence of the common normalization. -/
def NormalizedArthurStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ {B : BlockShape n} (A : Strings B) (τ : A.Series.{u,v} F)
    (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    (∀ x, ψ (c x) = ψ x) → A.DiscreteSeries F τ →
    let δ := A.weightBlocks F τ
    let v₀ := A.rowWeights
    (∃ J₀, UnitaryRowQuotients F B A.rows δ v₀ J₀ ∧
      HasTwistedLeviMatch.{u,v,z} F c hc hcont B J₀ σ) →
    let r := A.secondOrder
    let L := RegularRows F B A.rows δ (rowReversals B A.rows) v₀ ψ ν
    let M := IsReorderingValue.{u,v} F (B.flatten A.rows) (firstBlocks F B A.rows δ)
      (firstParameter B A.rows v₀) r ψ ν
    A.Matches σ ∧ (∃ Q, L Q) ∧ (∃! R, M R) ∧
    ∃ ρ : Equiv.Perm (Fin A.first.length),
      HEq (refinedPermutation B.reverse A.thetaRows σ) ρ ∧
      A.wPrime σ = A.second.reverse.blockPermutation (r⁻¹ * ρ * thetaWeyl r)⁻¹ ∧
      ∀ (Q : RowFamilies F B A.rows δ (rowReversals B A.rows))
        (R : ReorderingMap.{u,v} F (B.flatten A.rows) (firstBlocks F B A.rows δ)
          (firstParameter B A.rows v₀) r), L Q → M R →
      let J := rowImages.{u,v} F B A.rows δ v₀ Q
      let q := imageRowMaps.{u,v} F B A.rows δ v₀ Q
      let d := langlandsProjection.{u,v} F B A.rows δ v₀ Q r R
      let H := IsMatchedRows.{u,v,z} F c hc hcont B A.rows δ v₀ J σ q
      IsStandardProjection d ∧ (∃ δ' J' q', H δ' J' q') ∧
      ∀ δ' J' q', H δ' J' q' →
        let P := IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B A.rows δ v₀ J' J q σ
        (∃ e, IsCommonNormalization.{u,v,z} F c hc hcont ψ B A.rows δ' δ v₀ J' J q' q σ ρ r e ∧
          ArthurDiagram.{u,v,z} F c hc hcont ψ ν B A.rows δ' δ v₀ J' J q' q e σ ρ r d) ∧
        (∃ b, P b) ∧ ∀ b, P b →
          AgreesWithArthur.{u,v,z} F c hc hcont ψ ν B (permutedShape (B.flatten A.rows) r⁻¹) J' J
            (permutedBlocks r⁻¹ (firstBlocks F B A.rows δ))
            (permutedParameter (B := B.flatten A.rows) r⁻¹ (firstParameter B A.rows v₀)) σ b

end Langlands.Endoscopy.TwistedGL
