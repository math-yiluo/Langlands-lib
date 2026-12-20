import Langlands.Endoscopy.UntwistedGL.EqualExponentStatement
import Langlands.Endoscopy.TwistedGL.RowImageIdentificationStatement

/-! # Descent of the untwisted identity through the standard projection -/

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL

universe u v

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v₀ : ∀ i, Fin (S i).length → ℝ)
    (Q' : RowFamilies F B S δ' (rowReversals B S))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (σ : Equiv.Perm (Fin B.length))

/-- The reordered row data, recorded back on the original shape. The
presentations are transported along with the underlying blocks. -/
def PermutedRows : Prop :=
  permutedShape B σ = B ∧ HEq (permutedRefinement B S σ) S ∧
  HEq (fun i : Fin B.length => v₀ (σ⁻¹ i)) v₀ ∧
  HEq (fun i : Fin B.length => δ (σ⁻¹ i)) δ' ∧
  HEq (fun i : Fin B.length => Q (σ⁻¹ i)) Q'

end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
/-- The equal-exponent identity on the sorted tempered blocks implies the
identity for the induced unitary row quotients. The normalization is
specified on those tempered blocks before descent. -/
def CoTemperedRowsStatement : Prop :=
  EqualExponentStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v₀ : ∀ i, Fin (S i).length → ℝ)
    (Q' : RowFamilies F B S δ' (rowReversals B S))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (σ : Equiv.Perm (Fin B.length)) (r : Equiv.Perm (Fin (B.flatten S).length))
    (e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i)),
    let T := F.canonicalTopologicalData
    let D := B.flatten S
    let π' := firstBlocks F B S δ'
    let π := firstBlocks F B S δ
    let a := firstEquivalences.{u,v} F B S δ' δ e
    let J' := rowImages.{u,v} F B S δ' v₀ Q'
    let J := rowImages.{u,v} F B S δ v₀ Q
    let H := DescendsOnRows.{u,v} F B S δ' δ v₀ Q' Q e
    PermutedRows.{u,v} F B S δ' δ v₀ Q' Q σ →
    TemperedRows F B S δ → (∀ i, StrictAnti (v₀ i)) →
    RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q →
    UnitaryRowQuotients F B S δ v₀ J →
    Antitone (fun i => (firstParameter B S v₀ (r i)).re) →
    LeviNormalized.{u,v} F ψ (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (r⁻¹ * refinedPermutation B S σ * r) (reorderedEquivalences T D π' π a r) →
    (∃! b, H b) ∧ ∀ b, H b → BlockIdentity.{u,v} F ψ ν B J' J σ b 0

end Langlands.Endoscopy.UntwistedGL
