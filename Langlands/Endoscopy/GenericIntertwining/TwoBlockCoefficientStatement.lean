import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral

/-! # The GL maximal local coefficient with the signed representative -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining ProductLeviChamber BlockModels
open HarmonicAnalysis Whittaker MeasureTheory _root_.Polynomial

universe u v

set_option maxHeartbeats 1000000 in
/-- The local coefficient formula in the proof of AGIKMS Lemma 2.2.1,
expressed directly on the two induced models on a right half-plane. Both
Jacquet families and the Weyl integral use the same self-dual measure. -/
def TwoBlockCoefficientStatement : Prop :=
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
  ∀ (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ) (Pd : ℂ[X]),
    IsInversionPairFactors.{u,v} F ψ ν w π L e →
    IsBlockPairLPolynomial.{u,v} F ψ ν (contragredientBlock π (0 : Fin 2)) (π (1 : Fin 2)) Pd →
    ∃ c : ℝ, ∀ s : Fin 2 → ℂ, c < (s 0 - s 1).re →
      ∀ J : InducedMap T B π s π' (permutedParameter w s),
        IsIntertwiningIntegral ν.val.measure w π s J →
        ∀ f : induced T B π s,
          TwoBlock.gamma F L e Pd (s 0 - s 1) *
            (Ω' (permutedParameter w s)).val (source F E π' (permutedParameter w s) (J f)) =
            (Ω s).val (source F B π s f)

end Langlands.Endoscopy.GenericIntertwining
