import Langlands.Endoscopy.TwistedGL.LeftRectangleStatement
import Langlands.Endoscopy.TwistedGL.RowComparisonStatement

/-! # Pinned pullback of the row quotient in induction by stages -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

universe u v z

/-- Reverse the order of the rows and the order within each row. -/
abbrev thetaRefinement {n : ℕ} (B : BlockShape n) (S : BlockRefinement B) :
    BlockRefinement B.reverse := fun i => (S i.rev).reverse

/-- Negate the exponents and read the rows and their entries backwards. -/
def thetaOffsets {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (v : ∀ i, Fin (S i).length → ℝ) : ∀ i, Fin (thetaRefinement B S i).length → ℝ :=
  fun i j => -v i.rev j.rev

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q : RowMaps F B S δ v J)

local notation "𝕋" => F.canonicalTopologicalData

/-- The pinned action on the family of inner inducing lists. -/
def thetaRowBlocks : ∀ i, Blocks.{u,max u v} 𝕋 (thetaRefinement B S i) :=
  fun i => thetaBlocks F c hc hcont (S i.rev) (δ i.rev)

local notation "Sθ" => thetaRefinement B S
local notation "δθ" => thetaRowBlocks F c hc hcont B S δ
local notation "vθ" => thetaOffsets B S v
local notation "Jθ" => thetaBlocks F c hc hcont B J

set_option maxHeartbeats 1000000 in
/-- The maps out of the twisted real inductions are fixed by the pinned
section formula within each row, with no scalar choices on the quotients. -/
def IsPinnedRows (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ (i : Fin B.reverse.length) (x : refinedBlocks 𝕋 B S δ v i.rev),
    ∃ y : refinedBlocks 𝕋 B.reverse Sθ δθ vθ i,
      qθ i y = q i.rev x ∧ ∀ g : GeneralLinear (B.size i.rev) F.Carrier,
        inducedEval (yEquiv 𝕋 (Sθ i) (δθ i) (vθ i) y) g =
          thetaTensor F c hc hcont (S i.rev) (δ i.rev)
            (inducedEval (yEquiv 𝕋 (S i.rev) (δ i.rev) (v i.rev) x)
              (glTwist c (B.size i.rev) hc g))

set_option maxHeartbeats 1600000 in
/-- The projection on the reversed rows agrees with conjugation of the
original projection by pullback on the full and the coarse induction. -/
def PinnedRowProjection (qθ : RowMaps F B.reverse Sθ δθ vθ Jθ) : Prop :=
  ∀ (P : PinnedPullback F c hc hcont (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v))
    (Q : PinnedPullback F c hc hcont B J 0),
    HEq (fromRows.{u,v} F B.reverse Sθ δθ vθ Jθ qθ 0)
      (PinnedPullback.transport.{u,max u v,z} P Q (fromRows.{u,v} F B S δ v J q 0))

end Rows

set_option maxHeartbeats 1800000 in
/-- Pullback through induction in stages at zero outer parameter, with
identification of the flattened list and transport of the row hypotheses. -/
def PinnedRowsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u,max u v} F.canonicalTopologicalData B),
    let Sθ := thetaRefinement B S
    let δθ := thetaRowBlocks F c hc hcont B S δ
    let vθ := thetaOffsets B S v
    let Jθ := thetaBlocks F c hc hcont B J
    B.reverse.flatten Sθ = (B.flatten S).reverse ∧
    HEq (firstBlocks F B.reverse Sθ δθ) (thetaBlocks F c hc hcont (B.flatten S) (firstBlocks F B S δ)) ∧
    HEq (firstParameter B.reverse Sθ vθ) (thetaParameter (firstParameter B S v)) ∧
    (TemperedRows F B S δ → TemperedRows F B.reverse Sθ δθ) ∧
    ((∀ i, StrictAnti (v i)) → ∀ i, StrictAnti (vθ i)) ∧
    (UnitaryRowQuotients F B S δ v J → UnitaryRowQuotients F B.reverse Sθ δθ vθ Jθ) ∧
    ∀ q : RowMaps F B S δ v J,
      (∃! qθ, IsPinnedRows F c hc hcont B S δ v J q qθ) ∧
      ∀ qθ, IsPinnedRows F c hc hcont B S δ v J q qθ →
        ((∀ i, Function.Surjective (q i)) → ∀ i, Function.Surjective (qθ i)) ∧
        PinnedRowProjection F c hc hcont B S δ v J q qθ

end Langlands.Endoscopy.TwistedGL
