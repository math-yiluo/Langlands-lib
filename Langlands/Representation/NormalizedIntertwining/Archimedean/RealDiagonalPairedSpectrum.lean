import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalWeightSupport
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairedCharacterCoordinates

/-! # Two strings for a tensor induced from a complex Levi -/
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
open Langlands.Classification.SegmentProductCuspidalEmbedding
open private spectralString negativeWeightSum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights
open private SingleTranslation.index_left SingleTranslation.index_right SingleTranslation.grade from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem realDiagonalShiftedSupport_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    {x y : Fin n → ℂ} (s : ℂ)
    (h : realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) x = realPairedNormalizedCharacter σ hσ y) :
    realDiagonalShiftedSupport x s = realDiagonalShiftedSupport y s := by
  rw [realPairedNormalizedCharacter_changePairing _ _ σ hσ x, realPairedNormalizedCharacter_eq_iff,
    ← Multiset.coe_eq_coe] at h
  rw [realDiagonalShiftedSupport,realDiagonalShiftedSupport,h]

namespace SingleTranslation
variable {r : ℕ} (hr : 0 < r)
local notation "idx" => (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r))
local notation "B" => shape hr
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r

private theorem halves_sum {A : Type} [AddCommMonoid A] (f : Fin (r+r) → A) :
    (∑ j, f j) = (∑ i : Fin r, f ((B).index 1 i.rev)) + (∑ i : Fin r, f ((B).index 0 i.rev)) := by
  rw [← (idx).sum_comp f, Fintype.sum_sum_type, add_comm]
  apply congrArg₂ (· + ·)
  · rw [← Equiv.sum_comp Fin.revPerm (fun i => f (idx (Sum.inr i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [SingleTranslation.index_right]
    rfl
  · rw [← Equiv.sum_comp Fin.revPerm (fun i => f (idx (Sum.inl i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [SingleTranslation.index_left]
    rfl

variable (s : ℂ) (m : ℕ) (c : ℕ × ℕ) (b t : ℝ) (a : Fin 2 → ℂ)

private theorem paired_strings (h₀ : (a 0).re = b-t+1/2) (h₁ : (a 1).re = b+t-r+1/2)
    (w : Fin (r+r) → ℝ) (hw : RealDiagonalWeightBounds m c w)
    (hm : ∀ k, Monotone fun i => w ((B).index k i)) :
    RealDiagonalWeightSpectrum r m (b+s.re) t c.1 c.2
      ((realDiagonalShiftedSupport (realDiagonalWeightParameter B a w) s).map Complex.re) := by
  let v (k : Fin 2) (i : Fin r) := w ((B).index k i.rev)
  have hv (k) : Antitone (v k) := by
    intro i j hij
    exact hm k (show j.rev ≤ i.rev from Fin.rev_le_iff.mpr (by simpa using hij))
  refine ⟨v 1, v 0, hv 1, hv 0, fun i => ⟨(hw.2.1 _).1, (hw.2.1 _).2⟩, ?_, ?_, ?_⟩
  · exact (halves_sum hr (fun i => max 0 (-w i))).symm.trans_le hw.2.2.1
  · exact (halves_sum hr w).symm.trans hw.2.2.2
  · rw [realDiagonalShiftedSupport, Multiset.map_map, Multiset.map_coe, List.map_ofFn,
      ofFn_multiset_eq_sum, halves_sum hr, spectralString, spectralString,
      ofFn_multiset_eq_sum, ofFn_multiset_eq_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, realDiagonalWeightParameter, blockIndex_index B 1 i.rev, Complex.add_re,
        Complex.sub_re, Complex.ofReal_re, h₁, v]
      rw [SingleTranslation.index_right]
      simp [rho]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, realDiagonalWeightParameter, blockIndex_index B 0 i.rev, Complex.add_re,
        Complex.sub_re, Complex.ofReal_re, h₀, v]
      rw [SingleTranslation.index_left]
      simp [rho]
      ring

variable (Q : VoganThetaParabolic (glReal (r+r)))
  (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix (mergedComplexLeviPairing r) (mergedComplexLeviPairing_involutive r) A).BlockTriangular (OrderDual.toDual ∘ mergedComplexLeviGrade r))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (X : Block ℝ (r+r)) (C : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

/-- The character support of a tensor for the single complex Levi is bounded
by two strings with decreasing weight corrections. -/
def RealDiagonalPairedSpectrumStatement : Prop :=
  (a 0).re = b-t+1/2 → (a 1).re = b+t-r+1/2 →
  (∀ Y : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection Y)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ Y.val)) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = a (blockIndex B i)) →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ Y x, D.lieAction Y x = α (Q.projection Y) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (realBlockPairModule X) →
  RealDiagonalWeightBasis σ hσ C m c →
  RealDiagonalTensorSpectrum X s C r m (b+s.re) t c 0

theorem realDiagonalPairedSpectrum :
    RealDiagonalPairedSpectrumStatement hr s m c b t a Q hQ α D j X C := by
  intro h₀ h₁ hP ha hl hD hX hb x hx
  have hg (i : Fin (r+r)) : e i = if blockIndex B i = 0 then 1 else -1 := by
    obtain ⟨⟨a, j⟩, rfl⟩ := (B).indexEquiv.surjective i
    change e ((B).index a j) = if blockIndex B ((B).index a j) = 0 then 1 else -1
    rw [blockIndex_index, SingleTranslation.grade]
  have heq (i j : Fin (r+r)) : e i = e j ↔ blockIndex B i = blockIndex B j := by
    rw [hg, hg]
    generalize blockIndex B i = k
    generalize blockIndex B j = l
    fin_cases k <;> fin_cases l <;> simp
  have hlt (i j : Fin (r+r)) : blockIndex B i < blockIndex B j → e j < e i := by
    rw [hg, hg]
    generalize blockIndex B i = k
    generalize blockIndex B j = l
    fin_cases k <;> fin_cases l <;> simp
  obtain ⟨w,hw,hm,hχ⟩ := realDiagonalWeightSupport e σ hσ Q hQ B C m c α a
    (realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) x) D j (realBlockPairModule X)
    hP heq hb hlt ha hl hD hX hx
  rw [add_zero, realDiagonalShiftedSupport_eq σ hσ s hχ]
  exact paired_strings hr s m c b t a h₀ h₁ w hw hm

#check RealDiagonalPairedSpectrumStatement
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
