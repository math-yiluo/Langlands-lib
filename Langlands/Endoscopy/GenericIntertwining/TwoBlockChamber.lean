import Langlands.Endoscopy.GenericIntertwining.BlockChamber
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientStatement

/-! # Application of the GL two-block local coefficient -/

noncomputable section

set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.TwoBlock

open GeneralLinear NormalizedIntertwining ProductLeviChamber BlockModels
open Classification HarmonicAnalysis Whittaker MeasureTheory BlockLine

universe u v

/-- Scalar left after normalizing the unique two-block exchange. -/
def residualRatio {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L D : Fin 2 → Fin 2 → _root_.Polynomial ℂ) : ℂ :=
  blockRatio F L D (0, 1)

private theorem inversions_swap : permutationInversions 2 swap = {(0, 1)} :=
  permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl

/-- The signed two-block coefficient is precisely the chamber input, including
its target tensor convention. -/
theorem chamber_of_coefficient (h : TwoBlockCoefficientStatement.{u,v}) :
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
  let T := F.canonicalTopologicalData
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := isTopologicalRing T
  letI := T.fieldT2
  letI := T.secondCountableTopology
  letI : MeasurableSpace F.Carrier := borel _
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (N k : ℕ) (hk : 0 < k) (hkN : k < N),
  letI := T.generalLinearLocallyCompactSpace N
  letI := T.generalLinearNonarchimedean N
  letI : MeasurableSpace (GeneralLinear N F.Carrier) := borel _
  letI : BorelSpace (GeneralLinear N F.Carrier) := ⟨rfl⟩
  let B := twoBlock N k hk hkN
  let w : Equiv.Perm (Fin B.length) := TwoBlock.swap
  let E := permutedShape B w
  ∀ (π : Blocks.{u,max u v} T B),
    (∀ i, (π i).representation.IsIrreducible ∧ T.IsTempered (π i).representation) →
  ∀ (ω : functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T B π 0).representation), ω.val ≠ 0 →
  let π' := permutedBlocks w π
  let ω' := ω.val.comp (tensorReindex π w).symm.toLinearMap
  let U := upperUnipotent N F.Carrier
  let χ := entrywiseCharacter ψ.complex N
  ∀ (Ω : ∀ s, functionals U χ ((standard F B).ind (leviAction F B π s)))
    (Ω' : ∀ s, functionals U χ ((standard F E).ind (leviAction F E π' s))),
    JacquetFamily F B π ψ ν.val.measure ω.val Ω →
    JacquetFamily F E π' ψ ν.val.measure ω' Ω' →
  ∀ X : BlockLine.Operators.{u,v} (B := B) ν w π,
    X.ChamberEquation Ω Ω' ∧
    X.ValueEquation Ω Ω' (residualRatio F X.L X.D) := by
  intro p hp F T ψ ν N k hk hkN B w E π hπ ω hω π' ω' U χ Ω Ω' hΩ hΩ' X
  let a : Fin B.length × Fin B.length := ((0, 1) : Fin 2 × Fin 2)
  have he : permutationInversions B.length w = {a} := inversions_swap
  have hi : a ∈ permutationInversions B.length w := by
    rw [he]
    exact Finset.mem_singleton_self _
  obtain ⟨c, hc⟩ := h F ψ ν N k hk hkN π hπ ω hω Ω Ω' hΩ hΩ' X.L X.e
    (X.D (0 : Fin 2) (1 : Fin 2)) X.presentation.factors (X.dual _ hi)
  have hch : X.ChamberEquation Ω Ω' := by
    refine ⟨c, fun s hs J hJ f => ?_⟩
    rw [he, Finset.prod_singleton]
    exact hc s (hs _ hi) J hJ f
  have hsc := hch.scaled hΩ hΩ' hπ
  rw [he, Finset.prod_singleton] at hsc
  exact ⟨hch, hsc⟩

end Langlands.Endoscopy.GenericIntertwining.TwoBlock
