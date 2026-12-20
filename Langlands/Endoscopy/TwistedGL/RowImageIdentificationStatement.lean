import Langlands.Endoscopy.TwistedGL.RightRectangleStatement
import Langlands.Endoscopy.TwistedGL.RowComparisonStatement

/-! # Identifying the permuted quotient with a row image -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe u v

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (Q : RowFamilies F B S δ (rowReversals B S))

local notation "𝕋" => F.canonicalTopologicalData

/-- The quotient on each individual row before induction in stages. -/
abbrev imageRowMaps : RowMaps.{u,v} F B S δ v (rowImages.{u,v} F B S δ v Q) :=
  fun i => localImageQuot 𝕋 B S δ (rowReversals B S) v Q i

/-- Specify the isomorphism with the image by its action on all quotient vectors. -/
def IdentifiesRowImages (J : Blocks.{u,max u v} 𝕋 B) (q : RowMaps F B S δ v J)
    (b : BlockEquivalences 𝕋 B J (rowImages.{u,v} F B S δ v Q)) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ i x, (b i).toLinearEquiv (q i x) = imageRowMaps.{u,v} F B S δ v Q i x

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- For strict tempered rows, every specified presentation of the irreducible
quotients identifies canonically with the one obtained from regular row reversals.
The identification carries the induced maps into one another at every shift. -/
def RowImageIdentificationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (Q : RowFamilies F B S δ (rowReversals B S))
    (J : Blocks.{u,max u v} F.canonicalTopologicalData B) (q : RowMaps F B S δ v J),
    letI := F.canonicalTopologicalData.topology
    TemperedRows F B S δ → (∀ i, StrictAnti (v i)) → UnitaryRowQuotients F B S δ v J →
    RegularRows F B S δ (rowReversals B S) v ψ ν Q → (∀ i, Function.Surjective (q i)) →
    (∃! b, IdentifiesRowImages.{u,v} F B S δ v Q J q b) ∧
    ∀ b, IdentifiesRowImages.{u,v} F B S δ v Q J q b → ∀ t f,
      induceBlocks F.canonicalTopologicalData B J (rowImages.{u,v} F B S δ v Q) b t
        (fromRows.{u,v} F B S δ v J q t f) =
        rowQuotient.{u,v} F B S δ (rowReversals B S) v Q t f

end Langlands.Endoscopy.TwistedGL
