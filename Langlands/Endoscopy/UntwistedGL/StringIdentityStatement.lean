import Langlands.Endoscopy.UntwistedGL.CoTemperedRowsStatement
import Langlands.Endoscopy.TwistedGL.StringProjection
import Langlands.Endoscopy.TwistedGL.RightRectangleRows

/-! # Whittaker-normalized identifications for the untwisted identity -/

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL

universe u v

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n)

local notation "𝕋" => F.canonicalTopologicalData

/-- For a fixed identification of the permuted blocks up to isomorphism,
one can choose normalized block maps for all common shifts at once. -/
def CommonShiftIdentity : Prop :=
  ∀ (π' π : Blocks.{u,max u v} 𝕋 B) (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    (∀ i, (π i).representation.IsIrreducible ∧ (𝕋).IsTempered (π i).representation) →
    permutedShape B σ = B → HEq (permutedBlocks σ π) π' →
    Nonempty (BlockEquivalences 𝕋 B π' π) →
    ∃ e, LeviNormalized.{u,v} F ψ B π' π σ e ∧
      ∀ s : ℂ, BlockIdentity.{u,v} F ψ ν B π' π σ e (fun _ => s)

variable (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (t : ∀ i, Fin (S i).length → ℝ) (σ : Equiv.Perm (Fin B.length))

/-- Stabilization of the tempered data in each weight space. The primed
family is the permuted one in the coordinates of the original shape. -/
def StabilizesRows : Prop :=
  permutedShape B σ = B ∧ HEq (permutedRefinement B S σ) S ∧
  HEq (fun i : Fin B.length => t (σ⁻¹ i)) t ∧
  HEq (fun i : Fin B.length => δ (σ⁻¹ i)) δ' ∧
  Nonempty (∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i))

/-- Fix a nonzero Whittaker functional on the tensor of the row standard
modules by the maps induced from the weight spaces. -/
def StandardNormalized (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) : Prop :=
  LeviNormalized.{u,v} F ψ B (refinedBlocks 𝕋 B S δ' t) (refinedBlocks 𝕋 B S δ t) σ
    (fun i => productEquiv 𝕋 (D := S i) (ρ' := δ' i) (ρ := δ i) (t i) (e i))

/-- The image realization of the co-tempered blocks. The same
identifications normalize the sorted tensor and the outer standard
modules, then descend along the quotient maps. -/
def StringIdentity : Prop :=
  ∀ (A : Strings B) (τ : A.Series.{u,v} F), A.DiscreteSeries F τ →
    let R := A.rows
    let d := A.weightBlocks F τ
    let s := A.rowWeights
    let r := A.secondOrder
    let D := A.first
    let ρ := firstBlocks F B R d
    let H := RegularRows F B R d (rowReversals B R) s ψ ν
    (∃ Q, H Q) ∧ ∀ Q, H Q →
      let J := rowImages.{u,v} F B R d s Q
      UnitaryRowQuotients F B R d s J ∧
      ∀ (d' : ∀ i, Blocks.{u,max u v} 𝕋 (R i)) (w : Equiv.Perm (Fin B.length)),
        StabilizesRows.{u,v} F B R d' d s w →
        ∃ (Q' : RowFamilies F B R d' (rowReversals B R))
          (e : ∀ i, BlockEquivalences 𝕋 (R i) (d' i) (d i)),
          let ρ' := firstBlocks F B R d'
          let a := firstEquivalences.{u,v} F B R d' d e
          let J' := rowImages.{u,v} F B R d' s Q'
          let H' := DescendsOnRows.{u,v} F B R d' d s Q' Q e
          PermutedRows.{u,v} F B R d' d s Q' Q w ∧
          StandardNormalized.{u,v} F ψ B R d' d s w e ∧
          LeviNormalized.{u,v} F ψ (permutedShape D r⁻¹)
            (permutedBlocks r⁻¹ ρ') (permutedBlocks r⁻¹ ρ)
            (r⁻¹ * refinedPermutation B R w * r) (reorderedEquivalences 𝕋 D ρ' ρ a r) ∧
          (∃! b, H' b) ∧ ∀ b, H' b → BlockIdentity.{u,v} F ψ ν B J' J w b 0

end

/-- Specialization to common shifts and centered strings, including the
existence of the Whittaker-normalized identifications. -/
def StringIdentityStatement : Prop :=
  EqualExponentStatement.{u,v} → CoTemperedRowsStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ B : BlockShape n,
    CommonShiftIdentity.{u,v} F ψ ν B ∧ StringIdentity.{u,v} F ψ ν B

end Langlands.Endoscopy.UntwistedGL
