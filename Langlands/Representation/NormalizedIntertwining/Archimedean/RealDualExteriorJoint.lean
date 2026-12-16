import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLeading

/-! # Simultaneous isolation for a segment and a singleton -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.LocalFactor.Archimedean HighestStep Langlands.GeneralLinear
open ExteriorUpperBound
open private ExteriorUpperBound.char_eq from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorIsolation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem joint_strings {x y : Multiset ℂ} {p q r : ℕ} {u v a b : ℂ}
    (hx : ExteriorUpperBound x r p u v) (hy : ExteriorUpperBound y 1 q a b)
    (hv : v.re ≤ u.re - 1) (ha : u.re ≤ a.re) (hb : b.re ≤ u.re - 1)
    (hdeg : p+q = r+1)
    (he : x+y = (realSegmentComplexString r (u-1) + realSegmentComplexString r v) +
      (realSegmentComplexString 1 (a-1) + realSegmentComplexString 1 b)) :
    p = r ∧ q = 1 ∧ x = realSegmentComplexString r (u-1) + realSegmentComplexString r v ∧
      y = realSegmentComplexString 1 (a-1) + realSegmentComplexString 1 b := by
  let m := realSegmentComplexString r (u-1) + realSegmentComplexString r v + realSegmentComplexString 1 b
  have hm (z : ℂ) (hz : z ∈ m) : z.re ≤ u.re-1 := by
    rcases Multiset.mem_add.mp hz with h | h
    · rcases Multiset.mem_add.mp h with h | h
      · simpa using string_le _ _ z h
      · exact (string_le _ _ z h).trans hv
    · exact (string_le _ _ z h).trans hb
  have he' : x+y = m + {a-1} := by
    rw [he, string_succ 0 (a-1)]
    simp only [show realSegmentComplexString 0 (a-1-1) = 0 by simp [realSegmentComplexString],add_zero]
    unfold m
    ac_rfl
  obtain ⟨⟨t,ht,_⟩,hq,ey⟩ := hy.2 (by
    intro z hz
    have hz' : z ∈ m + {a-1} := he' ▸ Multiset.mem_add.mpr (Or.inr hz)
    rcases Multiset.mem_add.mp hz' with h | h
    · linarith [hm z h]
    · rw [Multiset.mem_singleton.mp h]; simp)
  have hxt : x+t = m := by
    rw [ht,add_comm ({a-1} : Multiset ℂ),← add_assoc] at he'
    exact add_right_cancel he'
  obtain ⟨_,hp,ex⟩ := hx.2 (fun z hz => hm z (hxt ▸ Multiset.mem_add.mpr (Or.inl hz)))
  exact ⟨by omega,by omega,ex (by omega),ey (by omega)⟩

/-- The upper real endpoint of the long block lies between the singleton
endpoints. The two factors then take their prescribed exterior degrees and
central characters at the joint target spectrum. -/
def RealDualExteriorJoint : Prop :=
  ∀ {N k : ℕ} {B : BlockShape N} (J X : Blocks ℝ B) (s : Fin B.length → ℂ)
    (i j : Fin B.length) (d e : ComplexCharacterData) (lam : Fin N → ℂ),
    IsRealUnitaryDiscreteBlock (.induced d) → IsRealUnitaryDiscreteBlock (.induced e) →
    ExteriorStepEntry k d (J i) (X i) → ExteriorStepEntry 0 e (J j) (X j) →
    (s i).re + k/2 + d.weight/2 ≤ (s j).re + e.weight/2 →
    (s j).re - e.weight/2 ≤ (s i).re + k/2 + d.weight/2 →
    (List.ofFn lam : Multiset ℂ) = realSegmentBlockSpectrum k (s i) (.induced d) +
      realSegmentBlockSpectrum 0 (s j) (.induced e) →
    DualExteriorIsolation X s (k+1) 1 (1/2) i j (centeredPairParameter _ k d)
      (centeredPairParameter _ 0 e) lam

#check RealDualExteriorJoint

theorem realDualExteriorJoint : RealDualExteriorJoint := by
  intro N k B J X s i j d e lam hd he hi hj htop hbot hl p q hdeg x y hxy hx hy
  obtain ⟨hiN,_,hiU,_⟩ := hi
  obtain ⟨hjN,_,hjU,_⟩ := hj
  rw [Nat.cast_zero,zero_div,add_zero,add_zero] at hjU
  let u := d.exponent+d.weight/2+1+k/2
  let v := d.exponent-d.weight/2+k/2
  let a := e.exponent+e.weight/2+1
  let b := e.exponent-e.weight/2
  have hl' : (List.ofFn lam : Multiset ℂ) =
      (realSegmentComplexString (k+1) (u+s i-1) + realSegmentComplexString (k+1) (v+s i)) +
      (realSegmentComplexString 1 (a+s j-1) + realSegmentComplexString 1 (b+s j)) := by
    rw [hl]
    simp only [realSegmentBlockSpectrum,realSegmentComplexHead,u,v,a,b]
    congr 3 <;> ring
  have hd' : 0 < (d.weight : ℝ) := by exact_mod_cast (show 0 < d.weight from hd.2)
  have hd0 : d.exponent.re = 0 := hd.1
  have he0 : e.exponent.re = 0 := he.1
  obtain ⟨hp,hq,ex,ey⟩ := joint_strings ((hiU p x hx).shift (s i)) ((hjU q y hy).shift (s j))
    (by simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.div_ofNat_re,Complex.intCast_re]; linarith)
    (by simp only [Complex.add_re,Complex.one_re,Complex.div_ofNat_re,Complex.intCast_re,Complex.natCast_re]; linarith)
    (by simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.div_ofNat_re,Complex.intCast_re,Complex.natCast_re]; linarith)
    hdeg (hxy.trans hl')
  refine ⟨hp,hq,ExteriorUpperBound.char_eq (s := s i) ?_ ex, ExteriorUpperBound.char_eq (s := s j) ?_ ey⟩
  · rw [centeredPairParameter_strings hiN]; congr 2 <;> ring
  · rw [centeredPairParameter_strings hjN]; simp

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
