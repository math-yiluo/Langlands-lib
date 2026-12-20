import Langlands.Endoscopy.TwistedGL.LeviQuotientNormalizationStatement
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetStatement

/-! # A common Whittaker normalization for the right rectangle -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
open GenericIntertwining.BlockModels

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q' : RowMaps F B S δ' v₀ J') (q : RowMaps F B S δ v₀ J)

local notation "𝕋" => F.canonicalTopologicalData

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The same block maps are normalized in the first and second orders.
Any descent of them to the row quotients has the normalization defined
on the standard module of the original Levi. -/
def IsCommonNormalization (σ : Equiv.Perm (Fin B.length))
    (ρ r : Equiv.Perm (Fin (B.flatten S).length))
    (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) : Prop :=
  let π' := firstBlocks F B S δ'
  let π := firstBlocks F B S δ
  let a := firstEquivalences.{u,v} F B S δ' δ e
  let a₂ := reorderedEquivalences 𝕋 (B.flatten S) π' π a r
  IsLeviNormalized.{u,v,z} F c hc hcont ψ (B.flatten S) π' π ρ a ∧
  IsLeviNormalized.{u,v,z} F c hc hcont ψ (permutedShape (B.flatten S) r⁻¹)
    (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) (r⁻¹ * ρ * thetaWeyl r) a₂ ∧
  ∀ b, IsRowDescent.{u,v} F B S δ' δ v₀ J' J q' q e b →
    IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B S δ v₀ J' J q σ b

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Assuming existence of the Jacquet families, the matched tempered rows
admit simultaneous normalization for both orders and for descent. -/
def RowNormalizationStatement : Prop :=
  JacquetExistence.{u,max u v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ}, 0 < n → (∀ x, ψ (c x) = ψ x) → ∀ {B : BlockShape n} (A : Strings B)
    (σ : Equiv.Perm (Fin B.length)) (ρ : Equiv.Perm (Fin A.first.length)),
    A.Matches σ → HEq (refinedPermutation B.reverse A.thetaRows σ) ρ →
  ∀ (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (A.rows i))
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q' : RowMaps F B A.rows δ' A.rowWeights J') (q : RowMaps F B A.rows δ A.rowWeights J),
    TemperedRows F B A.rows δ →
    IsMatchedRows.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J σ q δ' J' q' →
    Nonempty (∀ i, BlockEquivalences F.canonicalTopologicalData (A.rows i) (δ' i) (δ i)) →
    ∃ e, IsCommonNormalization.{u,v,z} F c hc hcont ψ B A.rows δ' δ A.rowWeights
      J' J q' q σ ρ A.secondOrder e

end Langlands.Endoscopy.TwistedGL
