import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorTrailing

/-! # Repeated translation on one member of a real pair -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean HighestStep
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
attribute [local instance 100] LieRing.ofAssociativeRing

theorem nextUnitary {d : ComplexCharacterData} (hu : IsRealUnitaryDiscreteBlock (.induced d)) :
    IsRealUnitaryDiscreteBlock (.induced (nextData d)) := by
  have hw : 0 < d.weight := hu.2
  exact ⟨hu.1,show 0 < d.weight + 1 by omega⟩

theorem nextWeight (d : ComplexCharacterData) : ((nextData d).weight : ℝ) = d.weight + 1 := by
  change ((d.weight + 1 : ℤ) : ℝ) = _
  push_cast
  rfl

theorem stepOfRank {n k N : ℕ} (hn : n = 1) (δ : Block ℝ (n+1)) (J : Block ℝ N)
    (hN : (k+1)*(n+1) = N) (c : ComplexCharacterData) (hδ : δ.IsIrreducibleAdmissible)
    (hd : IsRealLanglandsParameter δ [.induced c]) (hu : IsRealUnitaryDiscreteBlock (.induced c))
    (hJ : IsSegmentQuotient J δ k n.succ_pos hN (-(k : ℝ)/2)) :
    ∃ (δ' : Block ℝ (n+1)) (X : Block ℝ N), δ'.IsIrreducibleAdmissible ∧
      IsRealLanglandsParameter δ' [.induced (nextData c)] ∧
      IsSegmentQuotient X δ' k n.succ_pos hN (-(k : ℝ)/2) ∧ ExteriorStepEntry k c J X := by
  subst n
  exact exists_exteriorStepEntry hN c δ J hδ hd hu hJ

/-- Either the moving upper exponent dominates, or the moving singleton
dominates the bottom of the stationary upper string with separated strings. -/
def ExteriorStepCondition (n k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (i j : Fin 2)
    (c : ComplexCharacterData) (b : RealBlock) : Prop :=
  upperEndpoint k x j + realDiscreteParameter b ≤ upperEndpoint k x i + c.weight/2 ∨
  (k i = 0 ∧ n j = 1 ∧ ∃ e : ComplexCharacterData, b = .induced e ∧ 2 ≤ e.weight ∧
    (k j : ℝ) ≤ e.weight ∧ lowerEndpoint k x j + e.weight/2 ≤ (x i).re + c.weight/2)

private theorem separation {n k N M l : ℕ} (δ : Block ℝ (n+1)) (Y : Block ℝ M)
    (J X : Block ℝ N) (hM : (l+1)*(n+1) = M) (c : ComplexCharacterData) (b : RealBlock)
    (x y t : ℂ) (hu : IsRealUnitaryDiscreteBlock (.induced c)) (hstep : ExteriorStepEntry k c J X)
    (hδ : δ.IsIrreducibleAdmissible) (hb : IsRealLanglandsParameter δ [b])
    (hv : IsRealUnitaryDiscreteBlock b) (hY : IsSegmentQuotient Y δ l n.succ_pos hM (-(l : ℝ)/2))
    (ht : y-t = 1/2)
    (h : y.re + l/2 + realDiscreteParameter b ≤ x.re + k/2 + c.weight/2 ∨
      (k = 0 ∧ n = 1 ∧ ∃ e : ComplexCharacterData, b = .induced e ∧ 2 ≤ e.weight ∧
        (l : ℝ) ≤ e.weight ∧ y.re - l/2 + e.weight/2 ≤ x.re + c.weight/2)) :
    DualExteriorSeparation X Y x t (k+1) (centeredPairParameter N k c)
      (realSegmentBlockSpectrum k x (.induced c) + realSegmentBlockSpectrum l y b) := by
  rcases h with h | ⟨rfl,rfl,e,rfl,hw,hl,h⟩
  · exact realDualExteriorLeading J X Y c b l x y t hu hv hstep h
  · exact realDualExteriorTrailing δ J X Y hM c e x y t hu hstep hδ hb hv hY hw hl ht h

/-- A swap in the direction from the permuted pair to the original pair. -/
def CenteredSwap (n k : Fin 2 → ℕ) (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) : Prop :=
  ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
      (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.val

/-- One strict cross bound and the exterior step condition suffice for an
isomorphism of the two centered inductions. -/
def RealDualExteriorIteration : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1)) (J : Blocks ℝ (segmentBlockShape n k))
    (x : Fin 2 → ℂ) (d : Fin 2 → RealBlock) (i j : Fin 2) (c : ComplexCharacterData),
    (∀ l, (δ l).IsIrreducibleAdmissible) → (∀ l, IsRealLanglandsParameter (δ l) [d l]) →
    (∀ l, IsRealUnitaryDiscreteBlock (d l)) →
    (∀ l, IsSegmentQuotient (J l) (δ l) (k l) (n l).succ_pos rfl (-(k l : ℝ)/2)) →
    i ≠ j → n i = 1 → d i = .induced c →
    upperEndpoint k x i - lowerEndpoint k x j < 1 + (c.weight/2 - realDiscreteParameter (d j)) →
    ExteriorStepCondition n k x i j c (d j) → CenteredSwap n k J x

#check ExteriorStepCondition
#check CenteredSwap
#check RealDualExteriorIteration

theorem realDualExteriorIteration : RealDualExteriorIteration := by
  intro n k δ J x d i j c hδ hd hu hJ hij hn hi hcross hcond
  obtain ⟨r,hr⟩ := exists_nat_gt (upperEndpoint k x j - lowerEndpoint k x i -
    (1 + (c.weight/2 - realDiscreteParameter (d j))))
  induction r generalizing δ J x d c with
  | zero =>
    rw [Nat.cast_zero] at hr
    apply realCenteredPairWeightedSwap n k δ J x (realDiscreteParameter ∘ d)
      (fun l => ⟨hδ l,d l,hd l,hu l,rfl⟩) hJ
    intro a b hab
    have h : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by omega
    simp only [Function.comp_apply]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [hi,realDiscreteParameter]
      exact hcross.trans_le (by gcongr; exact le_abs_self _)
    · rw [abs_sub_comm,hi,realDiscreteParameter]
      exact (sub_neg.mp hr).trans_le (by gcongr; exact le_abs_self _)
  | succ r ih =>
    have hc := hd i
    have hcu := hu i
    rw [hi] at hc hcu
    obtain ⟨τ,X,hτ,hτd,hX,hstep⟩ := stepOfRank hn (δ i) (J i) rfl c (hδ i) hc hcu (hJ i)
    let δ' := Function.update δ i τ
    let π : Blocks ℝ (segmentBlockShape n k) := Function.update J i X
    let d' := Function.update d i (.induced (nextData c))
    let s := Function.update x j (x j - 1/2)
    have hiδ : δ' i = τ := Function.update_self _ _ _
    have hjδ : δ' j = δ j := Function.update_of_ne hij.symm _ _
    have hiπ : π i = X := Function.update_self _ _ _
    have hjπ : π j = J j := Function.update_of_ne hij.symm _ _
    have hid : d' i = .induced (nextData c) := Function.update_self _ _ _
    have hjd : d' j = d j := Function.update_of_ne hij.symm _ _
    have hsi : s i = x i := Function.update_of_ne hij _ _
    have hsj : s j = x j - 1/2 := Function.update_self _ _ _
    have ht : x j - s j = 1/2 := by rw [hsj]; ring
    have cases2 (l : Fin 2) : l = i ∨ l = j := by omega
    refine realDualExteriorCentered n k δ π J s x d i j hδ hd hu hJ hij hn hsi ht hjπ ?_ ?_
    · rw [hiπ,hjπ,hsi,hi]
      exact ⟨_,hstep.2.2.2,separation (δ j) (J j) (J i) X rfl c (d j) (x i) (x j) (s j)
        hcu hstep (hδ j) (hd j) (hu j) (hJ j) ht hcond⟩
    refine ih δ' π s d' (nextData c) ?_ ?_ ?_ ?_ hid ?_ ?_ ?_
    · intro l
      rcases cases2 l with rfl|rfl
      · rwa [hiδ]
      · rw [hjδ]; exact hδ _
    · intro l
      rcases cases2 l with rfl|rfl
      · rwa [hiδ,hid]
      · rw [hjδ,hjd]; exact hd _
    · intro l
      rcases cases2 l with rfl|rfl
      · rw [hid]; exact nextUnitary hcu
      · rw [hjd]; exact hu _
    · intro l
      rcases cases2 l with rfl|rfl
      · rwa [hiπ,hiδ]
      · rw [hjπ,hjδ]; exact hJ _
    · simp only [upperEndpoint,lowerEndpoint,hsi,hsj,hjd,nextWeight,Complex.sub_re,Complex.div_ofNat_re,
        Complex.one_re] at hcross ⊢
      linarith
    · rw [hjd]
      rcases hcond with h|⟨hk,hn',e,hb,hw,hl,h⟩
      · left
        simp only [upperEndpoint,hsi,hsj,nextWeight,Complex.sub_re,Complex.div_ofNat_re,Complex.one_re] at h ⊢
        linarith
      · refine Or.inr ⟨hk,hn',e,hb,hw,hl,?_⟩
        simp only [lowerEndpoint,hsi,hsj,nextWeight,Complex.sub_re,Complex.div_ofNat_re,Complex.one_re] at h ⊢
        linarith
    · simp only [upperEndpoint,lowerEndpoint,hsi,hsj,hjd,nextWeight,Complex.sub_re,Complex.div_ofNat_re,
        Complex.one_re,Nat.cast_succ] at hr ⊢
      linarith

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
