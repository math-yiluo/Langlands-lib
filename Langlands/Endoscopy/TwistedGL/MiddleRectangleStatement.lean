import Langlands.Endoscopy.TwistedGL.PinnedValueStatement
import Langlands.Endoscopy.TwistedGL.RowComparisonStatement

/-! # The middle rectangle of the GL standard-module comparison -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Classification

universe u v

section OrderedColumns

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {n : ℕ} (B D : BlockShape n)
  (J : Blocks.{u,max u v} F.canonicalTopologicalData B)
  (π : Blocks.{u,max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
  (σ : Equiv.Perm (Fin B.length)) (τ r r' : Equiv.Perm (Fin D.length))

local notation "𝕋" => F.canonicalTopologicalData

/-- The normalized map for the permutation from one global order to the other.
The target is specified using the second column's actual inducing data. -/
def IsAcrossOrders
    (U : InducedMap 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D τ) r'⁻¹ (permutedBlocks τ π))
      (permutedParameter (B := permutedShape D τ) r'⁻¹ (permutedParameter τ s))) : Prop :=
  IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D r⁻¹) (r'⁻¹ * τ * r) U

set_option maxHeartbeats 1200000 in
/-- Regular values on the two global orders and on the quotients, with the
identity of the two composites. No value is required for `τ` on `π` at `s`. -/
def MiddleRectangle
    (d : InducedMap 𝕋 D π s J 0)
    (d' : InducedMap 𝕋 (permutedShape D τ) (permutedBlocks τ π) (permutedParameter τ s)
      (permutedBlocks σ J) (permutedParameter σ 0)) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let H := IsAcrossOrders.{u,v} F ψ ν D π s τ r r'
  let K := IsNormalizedValue.{u,v} F ψ ν (B := B) σ J 0
  let L := IsReorderingValue.{u,v} F D π s r ψ ν
  let M := IsReorderingValue.{u,v} F (permutedShape D τ) (permutedBlocks τ π)
    (permutedParameter (B := D) τ s) r' ψ ν
  (∃! U, H U) ∧ (∃! R, K R) ∧ (∃! A, L A) ∧ (∃! A', M A') ∧
    ∀ U R, H U → K R → Function.Bijective U ∧ Function.Bijective R ∧
      ∀ A A', L A → M A' → ∀ f, d' (A' (U f)) = R (d (A f))

end OrderedColumns

set_option maxHeartbeats 2000000 in
/-- AGIKMS, Theorem 3.4.2, middle rectangle, for strict tempered rows
with unitarizable quotients and two weakly decreasing global orders. -/
def MiddleRectangleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B),
    TemperedRows F B S δ → (∀ i, StrictAnti (v i)) → UnitaryRowQuotients F B S δ v J →
    ∀ (q : RowMaps F B S δ v J) (σ : Equiv.Perm (Fin B.length))
      (r r' : Equiv.Perm (Fin (B.flatten S).length)),
      Antitone (fun i => (firstParameter B S v (r i)).re) →
      Antitone (fun i => (firstParameter B S v ((refinedPermutation B S σ)⁻¹ (r' i))).re) →
      MiddleRectangle.{u,v} F ψ ν B (B.flatten S) J (firstBlocks F B S δ)
        (firstParameter B S v) σ (refinedPermutation B S σ) r r'
        (fromRows.{u,v} F B S δ v J q 0) (fromPermutedRows.{u,v} F B S δ v J q σ 0)

end Langlands.Endoscopy.TwistedGL
