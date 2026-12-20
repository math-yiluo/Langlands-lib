import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Endoscopy.GenericIntertwining.BlockProduct
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral

/-! # The twisted block Whittaker equation at zero -/

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining Classification HarmonicAnalysis Whittaker MeasureTheory

universe u v z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

/-- Whittaker comparison on the original and permuted GL block models,
before any extension of the inducing representation. -/
def TwistedWhittaker : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) {N : ℕ} (B : BlockShape N),
  let T := F.canonicalTopologicalData
  letI := T.secondCountableTopology
  letI : MeasurableSpace F.Carrier := borel _
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (π : Blocks.{u,max u v} T B) (w : Equiv.Perm (Fin B.length)),
    (∀ i, (π i).representation.IsIrreducible ∧ T.IsTempered (π i).representation) →
    (∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) →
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
  ∀ R : InducedMap T B π 0 π' (permutedParameter w 0),
    IsNormalizedValue.{u,v} F ψ ν w π 0 R →
    ∀ f : induced T B π 0,
      (Ω' 0).val (source F E π' 0 (R f)) = (Ω 0).val (source F B π 0 f)

end Langlands.Endoscopy.GenericIntertwining.BlockModels
