import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorCentered

/-! # Translating the segment with largest upper complex exponent -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.LocalFactor.Archimedean HighestStep
open private discreteBlock segment from Langlands.Representation.NormalizedIntertwining.Archimedean.RealRaisedSegmentExistence
open private stepParameters from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem spectrum_le {d : RealBlock} (hd : IsRealUnitaryDiscreteBlock d) (k : ℕ) (x : ℂ)
    (z : ℂ) (hz : z ∈ realSegmentBlockSpectrum k x d) :
    z.re ≤ x.re + k/2 + realDiscreteParameter d := by
  rw [← realSegmentComplexHead_re k x d hd]
  cases d with
  | character e =>
    rw [realDiscreteParameter,add_zero]
    exact ExteriorUpperBound.string_le _ _ _ hz
  | induced e =>
    have hw : 0 < (e.weight : ℝ) := by exact_mod_cast (show 0 < e.weight from hd.2)
    simp only [realSegmentBlockSpectrum, Multiset.mem_add] at hz
    rw [realDiscreteParameter]
    rcases hz with h|h <;> have hs := ExteriorUpperBound.string_le _ _ _ h <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re] at hs <;> linarith

/-- Realize a raised segment with both its central projection and its upper
support estimate. In length one the raised segment is the discrete block itself. -/
theorem exists_exteriorStepEntry {k N : ℕ} (hn : (k+1)*2 = N) (d : ComplexCharacterData)
    (δ : Block ℝ 2) (J : Block ℝ N) (hδ : δ.IsIrreducibleAdmissible)
    (hd : IsRealLanglandsParameter δ [.induced d]) (hu : IsRealUnitaryDiscreteBlock (.induced d))
    (hJ : IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2)) :
    ∃ (δ' : Block ℝ 2) (X : Block ℝ N), δ'.IsIrreducibleAdmissible ∧
      IsRealLanglandsParameter δ' [.induced (nextData d)] ∧
      IsSegmentQuotient X δ' k (by decide) hn (-(k : ℝ)/2) ∧ ExteriorStepEntry k d J X := by
  have hw : 2 ≤ (nextData d).weight := by
    have h : 0 < d.weight := hu.2
    change 2 ≤ d.weight+1
    omega
  obtain ⟨δ',hδ',hd'⟩ := discreteBlock (nextData d) (by omega)
  have hds : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ' t :=
    ⟨_,.induced (nextData d),hd',⟨hu.1,by omega⟩,rfl⟩
  obtain ⟨ha,hb⟩ := stepParameters d
  have hp := realDualExteriorTranslation d δ δ' hδ hd hu hδ' hd' hn J
  by_cases hk : k = 0
  · subst k N
    have he := isSegmentQuotient_self_zero δ' hδ' (by decide) rfl
    refine ⟨δ',δ',hδ',hd',he,rfl,hJ.1,?_,hp δ' hJ he⟩
    have h := realDualExteriorSingleton δ' (nextData d) (1/2) hδ' hds hd' hw
    rw [ha,hb] at h
    rw [Nat.cast_zero,zero_div,add_zero,add_zero]
    exact h
  obtain ⟨X,hX⟩ := segment δ' hδ' hds k N hn
  refine ⟨δ',X,hδ',hd',hX,hn,hJ.1,?_,hp X hJ hX⟩
  have h := realDualExteriorSegment δ' (nextData d) (1/2) hδ' hds hd' hw k N X hn (by omega) hX
  rwa [ha,hb] at h

/-- The translated block carries the full exterior degree if its desired upper
exponent has real part at least that of the other segment's upper exponent. -/
def RealDualExteriorLeading : Prop :=
  ∀ {N M k : ℕ} (J X : Block ℝ N) (Y : Block ℝ M) (d : ComplexCharacterData) (e : RealBlock)
    (l : ℕ) (x y t : ℂ), IsRealUnitaryDiscreteBlock (.induced d) → IsRealUnitaryDiscreteBlock e →
    ExteriorStepEntry k d J X → y.re + l/2 + realDiscreteParameter e ≤ x.re + k/2 + d.weight/2 →
    DualExteriorSeparation X Y x t (k+1) (centeredPairParameter N k d)
      (realSegmentBlockSpectrum k x (.induced d) + realSegmentBlockSpectrum l y e)

#check RealDualExteriorLeading

theorem realDualExteriorLeading : RealDualExteriorLeading := by
  intro N M k J X Y d e l x y t hd he hstep hle p q hpq a b hab ha _
  obtain ⟨hn,_,hu,_⟩ := hstep
  have hb (z : ℂ) (hz : z ∈ (List.ofFn a : Multiset ℂ)) :
      z.re ≤ (d.exponent+d.weight/2+1+k/2).re - 1 := by
    have hm : z+x ∈ realDiagonalShiftedSupport a x := Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    have htot : z+x ∈ realDiagonalShiftedSupport a x + realDiagonalShiftedSupport b t := Multiset.mem_add.mpr (Or.inl hm)
    rw [hab] at htot
    have hs := Multiset.mem_add.mp htot
    have h : (z+x).re ≤ x.re + k/2 + d.weight/2 := by
      rcases hs with h | h
      · exact spectrum_le hd k x _ h
      · exact (spectrum_le he l y _ h).trans hle
    simp only [Complex.add_re,Complex.one_re,Complex.div_ofNat_re,Complex.intCast_re,Complex.natCast_re] at h ⊢
    linarith [show d.exponent.re = 0 from hd.1]
  obtain ⟨_,hp,ha'⟩ := (hu p a ha).2 hb
  have ep : p = k+1 := by omega
  refine ⟨ep,(realPairedNormalizedCharacter_eq_iff (Equiv.refl _) (fun _ => rfl) _ _).mpr
    (Multiset.coe_eq_coe.mp ?_)⟩
  rw [ha' ep,centeredPairParameter_strings hn]
  congr 2 <;> ring

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
