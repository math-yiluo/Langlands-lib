import Langlands.Endoscopy.TwistedGL.PinnedRowsStatement
import Langlands.Endoscopy.TwistedGL.TwistedWeylStatement
import Langlands.Endoscopy.TwistedGL.WeightGrouping

/-! # The row models on the target side of the twisted permutation -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length))

local notation "𝕋" => F.canonicalTopologicalData
local notation "Sθ" => thetaRefinement B S
local notation "δθ" => thetaRowBlocks F c hc hcont B S δ
local notation "vθ" => thetaOffsets B S v
local notation "Jθ" => thetaBlocks F c hc hcont B J

/-- Transport by equality from the permuted reversed refinement to the original
one, including the actual quotient maps on the real inductions. -/
def IsMatchedRows (q : RowMaps F B S δ v J)
    (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i)) (J' : Blocks.{u,max u v} 𝕋 B)
    (q' : RowMaps F B S δ' v J') : Prop :=
  HEq (fun i : Fin B.length => δθ (σ⁻¹ i)) δ' ∧
  HEq (permutedBlocks (B := B.reverse) σ Jθ) J' ∧
  ∃ qθ, IsPinnedRows.{u,v,z} F c hc hcont B S δ v J q qθ ∧
    HEq (fun i : Fin B.length => qθ (σ⁻¹ i)) q'

set_option maxHeartbeats 1600000 in
/-- Comparison with the two stages models, retaining the exact maps. -/
def MatchedProjections (q : RowMaps F B S δ v J)
    (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i)) (J' : Blocks.{u,max u v} 𝕋 B)
    (q' : RowMaps F B S δ' v J') : Prop :=
  let τ := refinedPermutation B.reverse Sθ σ
  HEq (permutedBlocks (B := B.reverse.flatten Sθ) τ (firstBlocks F B.reverse Sθ δθ))
    (firstBlocks F B S δ') ∧
  HEq (permutedParameter (B := B.reverse.flatten Sθ) τ (firstParameter B.reverse Sθ vθ))
    (firstParameter B S v) ∧
  ∀ qθ, IsPinnedRows.{u,v,z} F c hc hcont B S δ v J q qθ →
    HEq (fromPermutedRows.{u,v} F B.reverse Sθ δθ vθ Jθ qθ σ 0)
      (fromRows.{u,v} F B S δ' v J' q' 0)

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- Matching the widths at opposite weights matches the full refinements and
real exponents. It gives the same induced projection in either indexing. -/
def MatchedRowsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} {B : BlockShape n} (A : Strings B) (σ : Equiv.Perm (Fin B.length)),
    A.Matches σ →
    HEq (permutedRefinement B.reverse A.thetaRows σ) A.rows ∧
    HEq (fun i : Fin B.length => thetaOffsets B A.rows A.rowWeights (σ⁻¹ i)) A.rowWeights ∧
    ∀ (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (A.rows i))
      (J : Blocks.{u,max u v} F.canonicalTopologicalData B)
      (q : RowMaps F B A.rows δ A.rowWeights J),
      let H := IsMatchedRows.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J σ q
      (∃ δ' J' q', H δ' J' q') ∧
      ∀ δ' J' q', H δ' J' q' →
        (TemperedRows F B A.rows δ → TemperedRows F B A.rows δ') ∧
        (UnitaryRowQuotients F B A.rows δ A.rowWeights J →
          UnitaryRowQuotients F B A.rows δ' A.rowWeights J') ∧
        ((∀ i, Function.Surjective (q i)) → ∀ i, Function.Surjective (q' i)) ∧
        MatchedProjections.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J σ q δ' J' q'

end Langlands.Endoscopy.TwistedGL
