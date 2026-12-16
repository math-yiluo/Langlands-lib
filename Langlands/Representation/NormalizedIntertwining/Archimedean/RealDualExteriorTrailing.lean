import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorPrefix

/-! # Singleton translation at the lower end of the upper string -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.LocalFactor.Archimedean HighestStep
open ExteriorUpperBound
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem shifted_remainder {M k : ℕ} (δ : Block ℝ 2) (Y : Block ℝ M)
    (hn : (k+1)*2 = M) (e : ComplexCharacterData) (y t : ℂ)
    (hδ : δ.IsIrreducibleAdmissible) (he : IsRealLanglandsParameter δ [.induced e])
    (hu : IsRealUnitaryDiscreteBlock (.induced e))
    (hY : IsSegmentQuotient Y δ k (by decide) hn (-(k : ℝ)/2))
    (hw : 2 ≤ e.weight) (hk : (k : ℝ) ≤ e.weight) (ht : y-t = 1/2)
    (q : ℕ) (b : Fin M → ℂ) (hq : q ≤ 1) (hb : DualExteriorSupport Y q (1/2) b) :
    ∃ l m : Multiset ℂ, l ≤ realDiagonalShiftedSupport b t ∧
      realSegmentBlockSpectrum k y (.induced e) = l+m ∧ ∀ z ∈ m, z.re ≤ y.re - k/2 + e.weight/2 := by
  let u := realSegmentComplexHead k y (.induced e) + e.weight/2
  let v := realSegmentComplexHead k y (.induced e) - e.weight/2
  have hp := realDualExteriorPrefix δ e (1/2) hδ ⟨_,.induced e,he,hu,rfl⟩ he hw k M Y hn hY q b hq hb
  have hp' := Multiset.map_le_map (f := fun z => z+t) hp
  rw [string_shift,show e.exponent+e.weight/2+1/2+k/2+t = u by
    simp only [u,realSegmentComplexHead]; rw [← ht]; ring] at hp'
  refine ⟨realSegmentComplexString k u,{u-k} + realSegmentComplexString (k+1) v,hp',?_,?_⟩
  · have hl : realSegmentComplexString (k+1) u = realSegmentComplexString k u + {u-k} := by
      unfold realSegmentComplexString
      rw [Fin.sum_univ_castSucc]
      rfl
    change realSegmentComplexString (k+1) u + realSegmentComplexString (k+1) v = _
    rw [hl,add_assoc]
  · intro z hz
    rcases Multiset.mem_add.mp hz with h|h
    · rw [Multiset.mem_singleton.mp h]
      unfold u
      rw [Complex.sub_re,Complex.add_re,realSegmentComplexHead_re _ _ _ hu,
        Complex.div_ofNat_re,Complex.intCast_re,Complex.natCast_re]
      linarith
    apply (string_le _ _ z h).trans
    unfold v
    rw [Complex.sub_re,realSegmentComplexHead_re _ _ _ hu,Complex.div_ofNat_re,Complex.intCast_re]
    linarith

/-- To translate a singleton, compare its upper exponent to the bottom of the
other upper string, assuming the two strings of that segment do not cross. -/
def RealDualExteriorTrailing : Prop :=
  ∀ {N M k : ℕ} (δ : Block ℝ 2) (J X : Block ℝ N) (Y : Block ℝ M)
    (hn : (k+1)*2 = M) (d e : ComplexCharacterData) (x y t : ℂ),
    IsRealUnitaryDiscreteBlock (.induced d) → ExteriorStepEntry 0 d J X →
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced e] →
    IsRealUnitaryDiscreteBlock (.induced e) → IsSegmentQuotient Y δ k (by decide) hn (-(k : ℝ)/2) →
    2 ≤ e.weight → (k : ℝ) ≤ e.weight → y-t = 1/2 → y.re - k/2 + e.weight/2 ≤ x.re + d.weight/2 →
    DualExteriorSeparation X Y x t 1 (centeredPairParameter N 0 d)
      (realSegmentBlockSpectrum 0 x (.induced d) + realSegmentBlockSpectrum k y (.induced e))

#check RealDualExteriorTrailing

theorem realDualExteriorTrailing : RealDualExteriorTrailing := by
  intro N M k δ J X Y hn d e x y t hd hstep hδ he hu hY hw hk ht hle p q hpq a b hab ha hb
  obtain ⟨hN,_,hU,_⟩ := hstep
  obtain ⟨l,m,hl,hm,hrest⟩ := shifted_remainder δ Y hn e y t hδ he hu hY hw hk ht q b (by omega) hb
  have hs : realDiagonalShiftedSupport a x ≤ realSegmentBlockSpectrum 0 x (.induced d) + m := by
    have h := add_le_add (le_refl (realDiagonalShiftedSupport a x)) hl
    rw [hab,hm,add_comm l m,← add_assoc] at h
    exact le_of_add_le_add_right h
  rw [Nat.cast_zero,zero_div,add_zero,add_zero] at hU
  have hcap (z : ℂ) (hz : z ∈ (List.ofFn a : Multiset ℂ)) : z.re ≤ (d.exponent+d.weight/2+1).re - 1 := by
    have hz' : z+x ∈ realDiagonalShiftedSupport a x := Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    have h : (z+x).re ≤ x.re + d.weight/2 := by
      rcases Multiset.mem_add.mp (Multiset.mem_of_le hs hz') with h|h
      · simpa only [Nat.cast_zero,zero_div,add_zero,realDiscreteParameter] using spectrum_le hd 0 x _ h
      · exact (hrest _ h).trans hle
    simp only [Complex.add_re,Complex.one_re,Complex.div_ofNat_re,Complex.intCast_re] at h ⊢
    linarith [show d.exponent.re = 0 from hd.1]
  obtain ⟨_,hp,ha'⟩ := (hU p a ha).2 hcap
  have ep : p = 1 := by omega
  refine ⟨ep,(realPairedNormalizedCharacter_eq_iff (Equiv.refl _) (fun _ => rfl) _ _).mpr
    (Multiset.coe_eq_coe.mp ?_)⟩
  rw [ha' ep,centeredPairParameter_strings hN]
  simp

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
