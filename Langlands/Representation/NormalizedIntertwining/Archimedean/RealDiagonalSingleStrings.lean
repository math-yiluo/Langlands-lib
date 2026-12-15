import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalLineCharacter

/-! # Complex supports of a scalar line and a paired segment -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding

variable (k : ℕ) (s : ℂ)

theorem realDiagonalFixedCharacter (d : RealCharacterData) (X : Block ℝ (k+1))
    (hl : Nonempty ((realBlockPairModule X).Space ≃ₗ[ℂ] ℂ))
    (ha : ∀ i x, (realBlockPairModule X).lieAction
      (translationDiagonalLie (Equiv.refl _) (fun _ => rfl) (Pi.single i 1)) x = d.exponent • x) :
    RealDiagonalFixedBlock X k s (.character d) := by
  let v : TranslationFrame (k+1) := ⟨Equiv.refl _, fun _ => rfl⟩
  refine ⟨v,fun i => d.exponent - rho (k+1) i,?_,?_,?_⟩
  · symm
    rw [realDiagonalShiftedSupport,Multiset.map_coe,List.map_ofFn,ofFn_multiset_eq_sum,
      ← Equiv.sum_comp Fin.revPerm]
    change _ = realSegmentComplexString (k+1) (d.exponent + s + k / 2)
    apply Finset.sum_congr rfl
    intro i _
    simp [rho]
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring
  · intro z y
    rw [realDiagonalScalarCharacter v.perm v.invol X d.exponent hl ha z,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply]
    rfl
  · intro C m c hb
    have : FiniteDimensional ℂ (realBlockPairModule X).Space :=
      FiniteDimensional.of_injective hl.some.toLinearMap hl.some.injective
    have he : (realSegmentComplexHead k s (.character d)).re = d.exponent.re + k/2 + s.re := by
      simp [realSegmentComplexHead,Complex.div_ofNat_re]; ring
    unfold realDiagonalPadding
    rw [he]
    exact realDiagonalScalarSpectrum v.perm v.invol C m c X d.exponent s (d.exponent.re+k/2)
      (by push_cast; ring) ha hb

namespace SingleTranslation
open private exteriorOccurrences from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints
open private halves_sum from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalPairedSpectrum
open private mem_half index_left index_right from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

/-- The two unnormalized diagonal entries before the exterior correction. -/
def segmentDiagonal (k m : ℕ) (d : ComplexCharacterData) : Fin 2 → ℂ :=
  ![d.exponent + k/2 - (d.weight : ℂ)/2 - m + 1/2,
    d.exponent + k/2 + (d.weight : ℂ)/2 + m - (k+1 : ℕ) + 1/2]

variable (m : ℕ) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "B" => shape hr
local notation "S" => half hr 0
local notation "T" => half hr 1
local notation "c" => segmentDiagonal k m d
local notation "v₀" => (fun _ : Fin m => (S, T))

/-- The two shifted strings of the original segment after applying the
extremal correction to the raised diagonal parameter. -/
def RealDiagonalSingleStringsStatement : Prop :=
  realSegmentBlockSpectrum k s (.induced d) =
    realDiagonalShiftedSupport (realSegmentTranslationParameter B c v₀) s

theorem realDiagonalSingleStrings : RealDiagonalSingleStringsStatement k s m d := by
  have hw (a : Fin 2) (i : Fin r) : translationIndexWeight v₀ ((B).index a i) =
      if a = 0 then (m : ℝ) else -(m : ℝ) := by
    simp only [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences,
      mem_half, blockIndex_index B a i]
    fin_cases a <;> simp
  unfold RealDiagonalSingleStringsStatement
  symm
  rw [realDiagonalShiftedSupport, Multiset.map_coe,List.map_ofFn, ofFn_multiset_eq_sum, halves_sum hr]
  change _ = realSegmentComplexString r (d.exponent + s + k / 2 + (d.weight : ℂ)/2) +
    realSegmentComplexString r (d.exponent + s + k / 2 - (d.weight : ℂ)/2)
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, realSegmentTranslationParameter,blockIndex_index B 1 i.rev,hw]
    rw [index_right]
    simp [rho,segmentDiagonal]
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, realSegmentTranslationParameter,blockIndex_index B 0 i.rev,hw]
    rw [index_left]
    simp [rho,segmentDiagonal]
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring

theorem realDiagonalSingleStrings_zero : realSegmentBlockSpectrum k s (.induced d) =
    realDiagonalShiftedSupport (fun i => segmentDiagonal k 0 d (blockIndex B i) - rho (r+r) i) s := by
  have h := realDiagonalSingleStrings k s 0 d
  unfold RealDiagonalSingleStringsStatement at h
  rw [h]
  apply congrArg (fun f => realDiagonalShiftedSupport f s)
  funext i
  simp [realSegmentTranslationParameter,translationIndexWeight,exteriorTranslationWeight,exteriorOccurrences]

#check RealDiagonalSingleStringsStatement
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
