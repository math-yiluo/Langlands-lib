import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteSwapRefinementScalar
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointTransport

/-! # Normalizing ratios for opposite real refined permutations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealSwapRefinement

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape
open Langlands.Global.RankinSelbergGlobal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => realParameterSystem

variable {n : ℕ} {B : BlockShape n}

/-- The normalizing scalar multiplying the unnormalized operator on
singleton Langlands parameter lists. -/
def normalizationRatio (a : ℝˣ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → RealBlock) (s : Fin m → ℂ) : ℂ :=
  normalizingDenominator PS σ (fun l => [d l]) a s /
    normalizingNumerator PS σ (fun l => [d l]) s

private theorem normalizationRatio_prod (a : ℝˣ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → RealBlock) (s : Fin m → ℂ) :
    normalizationRatio a σ d s =
      ∏ p ∈ permutationInversions m σ, swapScalar a (d p.1) (d p.2) (s p.1 - s p.2) := by
  unfold normalizationRatio normalizingNumerator normalizingDenominator
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp only [List.map_cons, List.map_nil, swapScalar]
  rw [mul_comm, show 1 + s p.1 - s p.2 = 1 + (s p.1 - s p.2) by ring]
  rfl

private theorem normalizationRatio_opposite (a : ℝˣ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → RealBlock) (s : Fin m → ℂ) :
    normalizationRatio a σ d s *
      normalizationRatio a σ⁻¹ (fun l => d (σ⁻¹ l)) (fun l => s (σ⁻¹ l)) =
    ∏ p ∈ permutationInversions m σ,
      swapScalar a (d p.1) (d p.2) (s p.1 - s p.2) *
        swapScalar a (d p.2) (d p.1) (-(s p.1 - s p.2)) := by
  rw [normalizationRatio_prod, normalizationRatio_prod, prod_permutationInversions_inv σ,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, neg_sub]

/-- The data of the individual characters in the real singleton refinement. -/
def coordinateCharacter (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l) (p : Fin n) : RealCharacterData :=
  realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen
    (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2

private theorem coordinateCharacter_index (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l)
    (i : Fin B.length) (p : Fin (B.size i)) :
    coordinateCharacter d hlen (B.index i p) =
      realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen i p := by
  unfold coordinateCharacter
  rw [show B.indexEquiv.symm (B.index i p) = ⟨i, p⟩ from B.indexEquiv.symm_apply_apply ⟨i, p⟩]

/-- Refining the source and target of opposite real permutations preserves
the product of their normalizing scalars at nonreal inverted differences. -/
theorem normalizationRatio_refinement_opposite (a : ℝˣ) (σ : Equiv.Perm (Fin B.length))
    (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l)
    (hd : ∀ l x, d l = .induced x → 0 < x.weight) (s : Fin B.length → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length σ,
      (difference (d p.1) (d p.2) (s p.1 - s p.2)).im ≠ 0) :
    let ρ := singletonPermutation B σ
    let e := fun l => RealBlock.character (coordinateCharacter d hlen l)
    let t := singletonParameter B s
    normalizationRatio a ρ e t *
        normalizationRatio a ρ⁻¹ (fun l => e (ρ⁻¹ l)) (fun l => t (ρ⁻¹ l)) =
      normalizationRatio a σ d s *
        normalizationRatio a σ⁻¹ (fun l => d (σ⁻¹ l)) (fun l => s (σ⁻¹ l)) := by
  dsimp only
  rw [normalizationRatio_opposite, normalizationRatio_opposite, prod_singletonPermutation_inversions]
  apply Finset.prod_congr rfl
  intro p hp
  have hIndex (i : Fin B.length) (q : Fin (B.size i)) : singletonParameter B s (B.index i q) = s i := by
    unfold singletonParameter coordinateBlock
    rw [show B.indexEquiv.symm (B.index i q) = ⟨i, q⟩ from B.indexEquiv.symm_apply_apply ⟨i, q⟩]
  simp only [coordinateCharacter_index, hIndex]
  rw [← swapScalar_refine a (d p.1) (d p.2) (hd p.1) (hd p.2) _ (hs p hp),
    ← ofFn_realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen p.1,
    ← ofFn_realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen p.2]
  simp only [crossingProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem tensor_exponent (d e : RealBlock) (b : RealBlock)
    (hb : b ∈ d.tensor (RealLocalJacquet.dualBlock e)) :
    realBlockComplexExponent b = realBlockComplexExponent d - realBlockComplexExponent e := by
  cases d <;> cases e <;>
    simp only [RealLocalJacquet.dualBlock, RealBlock.tensor, List.mem_cons, List.mem_nil_iff,
      or_false] at hb <;>
    (first | subst b | rcases hb with rfl | rfl) <;>
    simp only [realBlockComplexExponent, ComplexCharacterData.mul, ComplexCharacterData.conj,
      RealCharacterData.inverse, ComplexCharacterData.inverse, RealCharacterData.mul,
      ComplexCharacterData.twistReal] <;> ring

private theorem pairL_den_ne_zero (d e : RealBlock) (z : ℂ)
    (hz : (difference d e z).im ≠ 0) :
    (realPairLFactor [d] [RealLocalJacquet.dualBlock e]).denominator z ≠ 0 := by
  rw [realPairLFactor, show realPairBlocks [d] [RealLocalJacquet.dualBlock e] =
    d.tensor (RealLocalJacquet.dualBlock e) by simp [realPairBlocks]]
  apply (realLFactor_regular_iff _ z).mpr
  constructor
  · intro b hb m hm
    have h := tensor_exponent d e (.character b) hb
    change b.exponent = _ at h
    rw [h] at hm
    have hi := congrArg Complex.im hm
    apply hz
    simp only [difference, Complex.add_im, Complex.sub_im, Complex.natCast_im, Complex.neg_im,
      Complex.mul_im, Complex.im_ofNat, mul_zero, zero_mul, add_zero, neg_zero] at hi ⊢
    linarith
  · intro b hb m hm
    have h := tensor_exponent d e (.induced b) hb
    change b.exponent = _ at h
    rw [h] at hm
    have hi := congrArg Complex.im hm
    apply hz
    simp only [difference, Complex.add_im, Complex.sub_im, Complex.natCast_im, Complex.neg_im,
      Complex.div_ofNat_im, zero_div, add_zero, neg_zero] at hi ⊢
    linarith

/-- Both cleared normalizing factors are nonzero if all inverted effective
differences are nonreal. -/
theorem normalizingFactors_ne_zero_of_nonreal (a : ℝˣ) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → RealBlock) (s : Fin m → ℂ)
    (hs : ∀ p ∈ permutationInversions m σ, (difference (d p.1) (d p.2) (s p.1 - s p.2)).im ≠ 0) :
    normalizingNumerator PS σ (fun l => [d l]) s ≠ 0 ∧
      normalizingDenominator PS σ (fun l => [d l]) a s ≠ 0 := by
  constructor
  · unfold normalizingNumerator
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h := hs p hp
    apply pairL_den_ne_zero (d p.1) (d p.2)
    simpa only [difference, Complex.add_im, Complex.sub_im, Complex.one_im, zero_add, add_zero] using h
  · unfold normalizingDenominator
    exact Finset.prod_ne_zero_iff.mpr fun p hp => mul_ne_zero (pairL_den_ne_zero _ _ _ (hs p hp))
      (Units.ne_zero _)

private theorem coordinateCharacter_im (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l) (p : Fin n) :
    (coordinateCharacter d hlen p).exponent.im = (realBlockComplexExponent (d (B.coordinateBlock p))).im := by
  change (realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen
    (B.coordinateBlock p) (B.indexEquiv.symm p).2).exponent.im = _
  have hmem : realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen
      (B.coordinateBlock p) (B.indexEquiv.symm p).2 ∈ realBlockCharacters (d (B.coordinateBlock p)) :=
    List.get_mem ..
  generalize he : realRefinementCharacter (fun l => realBlockCharacters (d l)) hlen
    (B.coordinateBlock p) (B.indexEquiv.symm p).2 = c at hmem ⊢
  generalize hb : d (B.coordinateBlock p) = b at hmem ⊢
  cases b with
  | character x =>
    simpa [realBlockCharacters, realBlockComplexExponent] using congrArg (fun y : RealCharacterData =>
      y.exponent.im) (List.mem_singleton.mp hmem)
  | induced x =>
    simp only [realBlockCharacters, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [realBlockComplexExponent, RealTemperedForm.cLow, RealTemperedForm.cHigh,
        RealJacquetFrobenius.charData]

/-- The source and refined effective differences have equal imaginary parts
on the refined parameter family. -/
theorem difference_refinement_im (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l)
    (s : Fin B.length → ℂ) (p q : Fin n) :
    (difference (.character (coordinateCharacter d hlen p)) (.character (coordinateCharacter d hlen q))
      (singletonParameter B s p - singletonParameter B s q)).im =
    (difference (d (B.coordinateBlock p)) (d (B.coordinateBlock q))
      (s (B.coordinateBlock p) - s (B.coordinateBlock q))).im := by
  simp only [difference, singletonParameter, Complex.add_im, Complex.sub_im,
    show ∀ c : RealCharacterData, realBlockComplexExponent (.character c) = c.exponent from fun _ => rfl,
    coordinateCharacter_im]

end Langlands.NormalizedIntertwining.Archimedean.RealSwapRefinement
