import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedCancellation
import Langlands.Representation.NormalizedIntertwining.AdjacentSliceRegularLocus
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryCompactNorm
import Langlands.Representation.NormalizedIntertwining.CompactInducedInnerProduct
import Langlands.Representation.Plancherel.PolynomialLinearTestBound

/-! # Bounds for the numerator on the regular unitary slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory
open Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {B : BlockShape N}

/-- A Haar measure for the Borel structure on the maximal compact subgroup. -/
def maximalCompactHaar (T : F.TopologicalData) (N : ℕ) :
    letI := T.topology
    letI : MeasurableSpace (maximalCompact T N) := borel _
    {μ : Measure (maximalCompact T N) // μ.IsHaarMeasure} := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup N
  let : MeasurableSpace (maximalCompact T N) := borel _
  let : BorelSpace (maximalCompact T N) := ⟨rfl⟩
  let : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _ T.isCompact_integers)
  exact ⟨Measure.haar, inferInstance⟩

variable {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {i j : Fin B.length}

variable {P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
    (permutedParameter (Equiv.swap i j))}
  {Q : RationalFamily (permutedBlocks (Equiv.swap i j) π)
    (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
      (permutedBlocks (Equiv.swap i j) π)) id
    (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j))}

local notation "T₀" => F.canonicalTopologicalData
local notation "σ" => Equiv.swap i j
local notation "Bσ" => permutedShape B σ
local notation "πσ" => permutedBlocks σ π

/-- The compact pairing identity bounds every algebraic test of the cleared
slice numerator on the common regular circle locus. -/
theorem adjacentSliceRestriction_hasBoundedSliceTestsOn
    (hadj : AdjointStatement.{uF, uV}) (hinv : NormalizedAdjacentInverseStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ k : Fin B.length, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (h : ∀ k : Fin B.length, letI := F.canonicalTopologicalData.topology
      InvariantPositiveForm (π k).representation)
    (hij : j.val = i.val + 1)
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P)
    (hQ : IsNormalizedPresentation.{uF, uV} F ψ ν (B := Bσ) σ πσ Q)
    (hreg : ∃ t, P.IsRegularAt (adjacentSlice i t)) :
    (P.adjacentSliceRestriction hreg).HasBoundedSliceTestsOn (P.commonAdjacentSliceRegularLocus Q) := by
  let := (T₀).topology
  let := isTopologicalRing T₀
  let := (T₀).fieldT2
  let := (T₀).generalLinearTopologicalGroup N
  let : MeasurableSpace (maximalCompact T₀ N) := borel _
  let : BorelSpace (maximalCompact T₀ N) := ⟨rfl⟩
  let : CompactSpace (maximalCompact T₀ N) :=
    isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _ (T₀).isCompact_integers)
  let μ : Measure (maximalCompact T₀ N) := (maximalCompactHaar T₀ N).val
  let : μ.IsHaarMeasure := (maximalCompactHaar T₀ N).property
  obtain ⟨b, hb⟩ := FiniteTensor.InvariantPositiveFormProof.exists_core (Fin (Bσ).length)
    (fun k => (πσ k : Type (max uF uV))) (fun k => (h (σ⁻¹ k)).toInnerProductCore)
  let c := permutedTensorCoreComap σ b
  let b₀ := compactInducedCore μ b 0
  let : NormedAddCommGroup (induced T₀ Bσ πσ 0) := b₀.toNormedAddCommGroup
  let : InnerProductSpace ℂ (induced T₀ Bσ πσ 0) := InnerProductSpace.ofCore b₀.toCore
  intro v ℓ
  let R := P.adjacentSliceRestriction hreg
  have hpoly := R.fixedSliceNumerator_polynomial v
  obtain ⟨C, _, htest⟩ := hpoly.exists_linear_test_norm_bound ℓ
  let A := Real.sqrt ((compactInducedCore μ c 0).inner v v).re
  refine ⟨C * A, fun z hz => ?_⟩
  let χ : (Set.univ : Set (ParameterCharacter T₀ Unit)) := ⟨sliceUnitaryPoint T₀ z, Set.mem_univ _⟩
  refine (htest χ).trans ?_
  obtain ⟨t, ht, htχ⟩ := exists_parameterPoint_eq_sliceUnitaryPoint T₀ z
  obtain ⟨hPs, hQs⟩ := (P.mem_commonAdjacentSliceRegularLocus_iff Q z t htχ).mp hz
  let s := adjacentSlice i t
  let sσ := permutedParameter (B := B) σ s
  have hs (k : Fin B.length) : (s k).re = 0 := by
    by_cases hk : k = i <;> simp [s, adjacentSlice, hk, ht]
  let f := extendParameterEquiv π 0 s v
  let w := extendParameterEquiv πσ sσ 0 (P.value s f)
  have hcore : (compactInducedCore μ b sσ).inner (P.value s f) (P.value s f) =
      (compactInducedCore μ c s).inner f f := by
    simp only [compactInducedCore_inner]
    exact adjacentValue_compact_self_inner hadj hinv hunn hπ h hij hP hQ b hb hs hPs hQs μ
      (maximalCompactHaar T₀ N).property f
  have hw : ‖w‖ = A := by
    change Real.sqrt ((compactInducedCore μ b 0).inner w w).re = _
    exact congrArg (fun x : ℂ => Real.sqrt x.re)
      ((compactInducedCore_extendParameterEquiv μ b 0 (P.value s f) (P.value s f)).trans
        (hcore.trans (compactInducedCore_extendParameterEquiv μ c s v v)))
  have hnumValue : P.num s f = P.denAt s • P.value s f := by
    change P.num s f = P.denAt s • ((P.denAt s)⁻¹ • P.num s f)
    rw [smul_smul, mul_inv_cancel₀ hPs, one_smul]
  have hnum : R.fixedSliceNumerator (sliceUnitaryPoint T₀ z) v = P.denAt s • w := by
    rw [← htχ, R.fixedSliceNumerator_parameterPoint]
    change extendParameterEquiv πσ sσ 0 (P.num s f) = _
    rw [hnumValue, map_smul]
  have hden : P.denAt s = R.den.val (sliceUnitaryPoint T₀ z) := by
    rw [← htχ]
    exact (P.adjacentSliceRestriction_denAt hreg t).symm
  change C * ‖R.fixedSliceNumerator (sliceUnitaryPoint T₀ z) v‖ ≤
    (C * A) * ‖R.den.val (sliceUnitaryPoint T₀ z)‖
  rw [hnum, norm_smul, hw, hden]
  exact le_of_eq (by ring)

end Langlands.NormalizedIntertwining
