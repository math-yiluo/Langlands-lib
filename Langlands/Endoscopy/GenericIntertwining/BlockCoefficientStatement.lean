import Langlands.Endoscopy.GenericIntertwining.BlockChamber
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral

/-! # Local coefficients on the GL convergence chamber -/

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker MeasureTheory

universe u v

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

/-- The product of the Rankin–Selberg coefficients for the inversions of a block
permutation, evaluated on the unnormalized integral in a right chamber. -/
def ChamberCoefficient : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {N : ℕ} (B : BlockShape N),
  let T := F.canonicalTopologicalData
  letI := T.secondCountableTopology
  letI : MeasurableSpace F.Carrier := borel _
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI : MeasurableSpace (GeneralLinear N F.Carrier) := borel _
  letI : BorelSpace (GeneralLinear N F.Carrier) := ⟨rfl⟩
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (π : Blocks.{u,max u v} T B) (w : Equiv.Perm (Fin B.length)),
    (∀ i, (π i).representation.IsIrreducible ∧ T.IsTempered (π i).representation) →
  ∀ (ω : functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T B π 0).representation), ω.val ≠ 0 →
  let E := permutedShape B w
  let π' := permutedBlocks w π
  let ω' := ω.val.comp (tensorReindex π w).symm.toLinearMap
  let U := upperUnipotent N F.Carrier
  let χ := entrywiseCharacter ψ.complex N
  ∀ (Ω : ∀ s, functionals U χ ((standard F B).ind (leviAction F B π s)))
    (Ω' : ∀ s, functionals U χ ((standard F E).ind (leviAction F E π' s))),
    JacquetFamily F B π ψ ν.val.measure ω.val Ω →
    JacquetFamily F E π' ψ ν.val.measure ω' Ω' →
  ∀ X : BlockLine.Operators.{u,v} ν w π, X.ChamberEquation Ω Ω'

end Langlands.Endoscopy.GenericIntertwining.BlockModels
