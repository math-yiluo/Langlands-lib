import Langlands.Endoscopy.TwistedGL.StandardWhittakerStatement
import Langlands.Endoscopy.TwistedGL.StandardDescent

/-! # Arthur's operator on the quotient of the ordered strings -/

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
/-- For normalized inducing tensors, identify the upper operator with the
Whittaker twist and the lower operator with its unique Arthur descent. -/
def ArthurOperators (B D : BlockShape n) (J' J : Blocks.{u,max u v} 𝕋 B)
    (π' π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin D.length))
    (b : BlockEquivalences 𝕋 B J' J) (e : BlockEquivalences 𝕋 D π' π) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let I := (induced 𝕋 D π s).representation
  let Y := (induced 𝕋 B J 0).representation
  let θ := glTwist c n hc
  let N := upperUnipotent n F.Carrier
  let χ := entrywiseCharacter ψ.complex n
  IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w e →
    ∀ U V, IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e U →
      IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b V →
      IsWhittakerOperator θ I N χ U ∧
      ∀ (Ω : functionals N χ I) (T : WhittakerTwist θ I Ω),
        IsArthurDescent Y T V ∧ ∀ A, IsArthurDescent Y T A → V = A

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q' : RowMaps F B S δ' v₀ J') (q : RowMaps F B S δ v₀ J)
    (e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- The entire diagram, including the standard projection comparison and the
identification of its horizontal operators after Levi normalization. -/
def ArthurDiagram (σ : Equiv.Perm (Fin B.length))
    (ρ r : Equiv.Perm (Fin (B.flatten S).length))
    (d : InducedMap 𝕋 (permutedShape (B.flatten S) r⁻¹)
      (permutedBlocks r⁻¹ (firstBlocks F B S δ))
      (permutedParameter r⁻¹ (firstParameter B S v₀)) J 0) : Prop :=
  let π' := firstBlocks F B S δ'
  let π := firstBlocks F B S δ
  let E := permutedShape (B.flatten S) r⁻¹
  let a := firstEquivalences.{u,v} F B S δ' δ e
  let a₂ := reorderedEquivalences 𝕋 (B.flatten S) π' π a r
  let H := IsRowDescent.{u,v} F B S δ' δ v₀ J' J q' q e
  TwistedDiagram.{u,v,z} F c hc hcont ψ ν B S δ' δ v₀ J' J q' q e σ ρ r d ∧
  ∀ b, H b →
    ArthurOperators.{u,v,z} F c hc hcont ψ ν B E J' J
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (permutedParameter (B := B.flatten S) r⁻¹ (firstParameter B S v₀))
      σ (r⁻¹ * ρ * thetaWeyl r) b a₂

end
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
/-- Theorem 1.9.1 on the ordered GL strings, assuming the comparison for
tempered blocks at zero. The lower map is the actual normalized twisted value. -/
def ArthurComparisonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ {B : BlockShape n} (A : Strings B) (τ : A.Series.{u,v} F)
    (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    (∀ x, ψ (c x) = ψ x) → A.DiscreteSeries F τ → A.Matches σ →
    HasTemperedComparison.{u,v,z} F c hc hcont ψ ν n →
    let δ := A.weightBlocks F τ
    let v₀ := A.rowWeights
    let r := A.secondOrder
    let L := RegularRows F B A.rows δ (rowReversals B A.rows) v₀ ψ ν
    let M := IsReorderingValue.{u,v} F (B.flatten A.rows) (firstBlocks F B A.rows δ)
      (firstParameter B A.rows v₀) r ψ ν
    (∃ Q, L Q) ∧ (∃! R, M R) ∧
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
        ∀ e, ArthurDiagram.{u,v,z} F c hc hcont ψ ν B A.rows δ' δ v₀ J' J q' q e σ ρ r d

end Langlands.Endoscopy.TwistedGL
