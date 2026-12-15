import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonProjectedTranslation

/-! # Swapping a real discrete singleton across a segment of characters -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic
open Langlands.LocalFactor.Archimedean Langlands.Archimedean.Kostant
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.Classification.SegmentProductCuspidalEmbedding
open private upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private realCenteredPair_nontrivial inducedNontrivial_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
attribute [local instance 100] LieRing.ofAssociativeRing

namespace SingleTranslation
section
variable {n N : ℕ} (k : ℕ) (δ : Block ℝ (n+1)) (J : Block ℝ N) (s : ℂ) (d : RealBlock)
  (h : (k+1)*(n+1) = N) (hδ : δ.IsIrreducibleAdmissible) (hd : IsRealLanglandsParameter δ [d])
  (hu : IsRealUnitaryDiscreteBlock d) (hJ : IsSegmentQuotient J δ k (Nat.succ_pos n) h (-(k : ℝ)/2))
include hδ hd hu hJ

theorem character_fixed (hn : n = 0) : RealDiagonalFixedBlock J k s d := by
  subst n
  obtain rfl : N = k+1 := h.symm.trans (Nat.mul_one _)
  cases d with
  | character a =>
    obtain ⟨hl,ha⟩ := realCharacterSegmentLine k δ J a hδ hd hu hJ
    exact realDiagonalFixedCharacter k s a J hl ha
  | induced a =>
    have hR := (RealCartanBlockLayout.realRank_singleton (.induced a)).symm.trans hd.1
    exact (by change 2 = 1 at hR; omega)

theorem singleton_raised (hk : k = 0) (hn : n = 1) (m : ℕ) :
    ∃ (δ' : Block ℝ (n+1)) (X : Block ℝ N), δ'.IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem δ' (realDiscreteParameter d + m) ∧
      IsSegmentQuotient X δ' k (Nat.succ_pos n) h (-(k : ℝ)/2) ∧ RealProjectedRaisedBlock X J k m s d := by
  subst n k N
  cases d with
  | character a =>
    have hR := (RealCartanBlockLayout.realRank_singleton (.character a)).symm.trans hd.1
    exact (by change 1 = 2 at hR; omega)
  | induced a => exact (Singleton.projectedTranslation δ J a s m hδ hd hu hJ).2
end

variable (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1)) (J : Blocks ℝ (segmentBlockShape n k))
  (x : Fin 2 → ℂ) (d : Fin 2 → RealBlock)
local notation "t" => realDiscreteParameter ∘ d
local notation "g" => upperEndpoint k x 1 - upperEndpoint k x 0

/-- The singleton can be raised when its discrete parameter dominates the other
one and the other quotient satisfies the fixed block spectral estimate. -/
theorem upperSwap_of_fixed
    (hδ : ∀ a, (δ a).IsIrreducibleAdmissible) (hd : ∀ a, IsRealLanglandsParameter (δ a) [d a])
    (hu : ∀ a, IsRealUnitaryDiscreteBlock (d a))
    (hJ : ∀ a : Fin 2, IsSegmentQuotient (J a) (δ a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2))
    (hn : n 1 = 1) (hk : k 1 = 0) (hmax : 0 ≤ g) (hgap : g < 1)
    (ht : 0 ≤ (t) 0) (hb : g ≤ (t) 1 - (t) 0)
    (hfixed : RealDiagonalFixedBlock (J (0 : Fin 2)) (k 0) (x 0) (d 0)) :
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1 := by
  let m := k 0
  obtain ⟨τ,X,hτ,hz,hX,hraise⟩ := singleton_raised (k 1) (δ 1) (J (1 : Fin 2)) (x 1) (d 1) rfl
    (hδ 1) (hd 1) (hu 1) (hJ (1 : Fin 2)) hk hn m
  let δ' := Function.update δ 1 τ
  let π : Blocks ℝ (segmentBlockShape n k) := Function.update J (1 : Fin 2) X
  let z := realRaisedParameter d 1 m
  have hfix : π (0 : Fin 2) = J (0 : Fin 2) := Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _
  have hchange : π (1 : Fin 2) = X := Function.update_self _ _ _
  have hτ₀ : δ' 0 = δ 0 := Function.update_of_ne (by decide) _ _
  have hτ₁ : δ' 1 = τ := Function.update_self _ _ _
  have hδ' (a) : (δ' a).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ' a) (z a) := by
    fin_cases a
    · change (δ' 0).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ' 0) (z 0)
      rw [hτ₀,show z 0 = (t) 0 by simp [z,realRaisedParameter]]
      exact ⟨hδ 0,d 0,hd 0,hu 0,rfl⟩
    · change (δ' 1).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ' 1) (z 1)
      rw [hτ₁,show z 1 = (t) 1 + m by simp [z,realRaisedParameter]]
      exact ⟨hτ,hz⟩
  have hπ (a : Fin 2) : IsSegmentQuotient (π a) (δ' a) (k a) (n a).succ_pos rfl (-(k a : ℝ)/2) := by
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
    · rw [hfix,hτ₀]; exact hJ (0 : Fin 2)
    · rw [hchange,hτ₁]; exact hX
  have hut : (t) 0 ≤ (t) 1 := sub_nonneg.mp (hmax.trans hb)
  have hbound : |(realSegmentComplexHead (k 1) (x 1) (d 1)).re -
      (realSegmentComplexHead (k 0) (x 0) (d 0)).re| ≤ (t) 1 - (t) 0 := by
    rw [realSegmentComplexHead_re _ _ _ (hu 1),realSegmentComplexHead_re _ _ _ (hu 0)]
    exact (abs_of_nonneg hmax).le.trans hb
  rw [← hchange] at hraise
  obtain ⟨hshift,hdiag⟩ := realProjectedSegmentImage n k π J x d 1 0 m hu (by decide) hfix
    ht hut hbound hraise (hfix ▸ hfixed)
  have hsep : (m : ℝ) ≤ |z 0 - z 1| := by
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    simp [z,realRaisedParameter]
    simp only [Function.comp_apply] at hut
    linarith
  have hw : RealCenteredPairWeightedBound k x z :=
    realCenteredPairWeightedBound_of_upper hk (sub_nonneg.mp hmax)
      (by change (m : ℝ) + g < 1 + |z 0 - z 1|; linarith)
  obtain ⟨f,hf⟩ := realCenteredPairWeightedSwap n k δ' π x z hδ' hπ hw
  let q := fun a : Fin 2 => if a = 1 then k 1 + 1 else 0
  let C := segmentBlockShape n k
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  have hδExist (i : Fin 2) : (δ i).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (δ i) v := ⟨hδ i,_,d i,hd i,hu i,rfl⟩
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i))
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  refine realProjectedImage_swap (B := C) π J x (k 1 + 1) m (realSegmentExponentSupport k x d)
    swapBlocks rfl (fun a => (hJ a).1) (realCenteredPair_nontrivial n k δ J x hδExist hJ)
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz')
    (realCenteredSegmentCharacter n k δ J x d hδExist hd hJ)
    (realSegmentSupportCharacter n k δ J x d hδExist hd hJ swapBlocks) q ?_ ?_ ⟨f,hf.1⟩ hdiag
  · simp [q]
  · intro a
    have cases2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases2 a with rfl|rfl
    · have h0 : RealBlockExteriorShift (q 0) m (π (0 : Fin 2)) (J (0 : Fin 2)) := Or.inl ⟨by simp [q],hfix⟩
      exact h0.embedding
    · simpa [q] using hshift
end SingleTranslation

/-- The upper lattice swap for a segment of characters and a size-two discrete singleton. -/
def RealCharacterSegmentDiscreteSwap : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i : Fin 2, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    n 0 = 0 → n 1 = 1 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1

theorem realCharacterSegmentDiscreteSwap : RealCharacterSegmentDiscreteSwap := by
  intro n k δ J x t hδ hJ hn₀ hn₁ hk hlat g hgap
  choose d hd hu hz using fun a => (hδ a).2
  have he : t = realDiscreteParameter ∘ d := funext fun a => (hz a).symm
  subst t
  have ht₀ := ((realDiscreteParameter_rank (hd 0) (hu 0)).resolve_right fun h => by omega).2
  have ht₁ := ((realDiscreteParameter_rank (hd 1) (hu 1)).resolve_left fun h => by omega).2
  have hbound := realLatticeUpperEndpointsBound n k δ x (realDiscreteParameter ∘ d)
    (fun a => (hδ a).2) hlat hgap
  apply SingleTranslation.upperSwap_of_fixed n k δ J x d (fun a => (hδ a).1) hd hu hJ hn₁ hk
  · change 0 ≤ g; rcases hgap with e|e <;> linarith
  · change g < 1; rcases hgap with e|e <;> linarith
  · exact ht₀.ge
  · rw [abs_sub_comm, Function.comp_apply, Function.comp_apply,
      abs_of_nonneg (sub_nonneg.mpr (ht₀.le.trans ht₁.le))] at hbound
    exact hbound
  · exact SingleTranslation.character_fixed (k 0) (δ 0) (J (0 : Fin 2)) (x 0) (d 0) rfl (hδ 0).1
      (hd 0) (hu 0) (hJ (0 : Fin 2)) hn₀

/-- The remaining upper swap when the longer segment is built from a discrete series of size two. -/
def RealLongDiscreteSwap : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    n 0 = 1 → 0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) → 1 + |t 0 - t 1| ≤ (k 0 : ℝ) + g →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1

theorem realLongDiscreteSwapReduction (h : RealLongDiscreteSwap) : DiscreteSeriesSegmentDiagramAtPointStatement := by
  apply realLatticeUpperWeightedReduction
  intro n k δ J x t hδ hJ htwo hk₀ hk₁ hlat g hgap hwide
  obtain ⟨d,hd,hu,_⟩ := (hδ 0).2
  rcases realDiscreteParameter_rank hd hu with ⟨hn,_⟩|⟨hn,_⟩
  · have hn₁ : n 1 = 1 := by
      obtain ⟨i,hi⟩ := htwo
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · omega
      · exact hi
    exact realCharacterSegmentDiscreteSwap n k δ J x t hδ hJ hn hn₁ hk₁ hlat hgap
  · exact h n k δ J x t hδ hJ hn hk₀ hk₁ hlat hgap hwide

#check RealCharacterSegmentDiscreteSwap
#check RealLongDiscreteSwap
end Langlands.NormalizedIntertwining.Archimedean
