import Langlands.Endoscopy.TwistedGL.LeviTensorNormalizationStatement

/-! # The Whittaker normalization on the standard module of the outer Levi -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- Normalize on the tensor of the actual standard modules in the rows,
then descend through their tensor quotient. No block identifications on
the finer Levi are part of the condition. -/
def IsNormalizedLeviQuotient {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B) (q : RowMaps F B S δ v₀ J)
    (σ : Equiv.Perm (Fin B.length)) (b : BlockEquivalences F.canonicalTopologicalData B J' J) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let T := F.canonicalTopologicalData
  let Y := refinedBlocks T B S δ v₀
  let Q : BlockTensor T B Y →ₗ[ℂ] BlockTensor T B J :=
    PiTensorProduct.map (fun i => (q i).toLinearMap)
  ∃ (h : permutedShape B.reverse σ = B)
    (hJ : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J)) J')
    (Y' : Blocks.{u,max u v} T B)
    (hY : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B Y)) Y')
    (a : BlockEquivalences T B Y' Y),
    IsLeviNormalized.{u,v,z} F c hc hcont ψ B Y' Y σ a ∧
    ∀ x, Q (leviIdentification.{u,v,z} F c hc hcont B Y' Y σ h hY a x) =
      leviIdentification.{u,v,z} F c hc hcont B J' J σ h hJ b (Q x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- A normalization via the row standard modules determines the tensor
on the quotients and hence the lower twisted operator independently of
all block choices. -/
def LeviQuotientNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → (∀ x, ψ (c x) = ψ x) →
  ∀ (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)) (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B) (q : RowMaps F B S δ v₀ J)
    (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    let H := IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B S δ v₀ J' J q σ
    TemperedRows F B S δ → (∀ i, Antitone (v₀ i)) → (∀ i, Function.Surjective (q i)) →
    ∀ b b', H b → H b' →
      PiTensorProduct.map (fun i => (b i).toLinearMap) =
        PiTensorProduct.map (fun i => (b' i).toLinearMap) ∧
      ∀ V, IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b V ↔
        IsTwistedValue.{u,v,z} F c hc hcont ψ ν B J' J 0 σ b' V

end Langlands.Endoscopy.TwistedGL
