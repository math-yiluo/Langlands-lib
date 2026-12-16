import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSegment

/-! # Exterior translation of a partial segment induction in either order -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.GeneralLinear Langlands.RealReductive
open Langlands.LocalFactor.Archimedean HighestStep
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A block projection together with the upper bounds needed to isolate it
when the segment is extended at the top. -/
def ExteriorStepEntry {N : ℕ} (k : ℕ) (d : ComplexCharacterData) (J X : Block ℝ N) : Prop :=
  (k+1)*2 = N ∧ J.IsIrreducibleAdmissible ∧
  DualExteriorUpper X (k+1) (1/2) (d.exponent+d.weight/2+1+k/2) (d.exponent-d.weight/2+k/2) ∧
  RealSegmentCentralProjection (dualExteriorCharacter (centeredPairParameter N k d))
    (realBlockPairModule J) (dualExteriorTensor X (k+1) (1/2))

/-- Projection for the two-block induction with a highest singleton in either
position, from the projection and upper bounds for its two entries. -/
def RealDualExteriorPartial : Prop :=
  ∀ {N k : ℕ} {B : BlockShape N} (J X : Blocks ℝ B) (s : Fin B.length → ℂ)
    (i j : Fin B.length) (d : ComplexCharacterData),
    (k+1+1)*2 = N → B.length = 2 → i ≠ j → 0 < d.weight →
    s i = ((k+1 : ℕ) : ℂ)/2 → s j = -(1/2) →
    ExteriorStepEntry 0 d (J i) (X i) → ExteriorStepEntry k d (J j) (X j) →
    Nontrivial (inducedKFinite J s) →
    HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J s).lieAction
      (dualExteriorCharacter (centeredPairParameter N (k+1) d)) →
    RealSegmentCentralProjection (dualExteriorCharacter (centeredPairParameter N (k+1) d))
      (realInducedPairModule J s) (realInducedTensorModule X s (shiftedWedgePair N (k+1+1) (1/2)))

#check ExteriorStepEntry
#check RealDualExteriorPartial

theorem realDualExteriorPartial : RealDualExteriorPartial := by
  intro N k B J X s i j d hn hB hij hd hi hj ei ej hnz hχ
  obtain ⟨hiN,hiJ,hiU,hiP⟩ := ei
  obtain ⟨hjN,hjJ,hjU,hjP⟩ := ej
  have hJ (l : Fin B.length) : (J l).IsIrreducibleAdmissible := by
    rcases (show l = i ∨ l = j by omega) with rfl | rfl <;> assumption
  let u := d.exponent+d.weight/2+1
  let v := d.exponent-d.weight/2
  let a := centeredPairParameter (B.size i) 0 d
  let b := centeredPairParameter (B.size j) k d
  let lam := centeredPairParameter N (k+1) d
  rw [Nat.cast_zero,zero_div,add_zero,add_zero] at hiU
  have hgap : v.re ≤ u.re-2 := by
    simp only [u,v,Complex.add_re,Complex.one_re,Complex.sub_re,Complex.div_ofNat_re,Complex.intCast_re]
    linarith [show (1 : ℝ) ≤ d.weight by exact_mod_cast (show 1 ≤ d.weight by omega)]
  have hs : u + k/2 + s j = u + s i - 1 := by rw [hi,hj,Nat.cast_add,Nat.cast_one]; ring
  have ha : (List.ofFn a : Multiset ℂ) = realSegmentComplexString 1 (u-1) +
      realSegmentComplexString 1 v := by
    rw [centeredPairParameter_strings hiN]
    simp [u,v]
  have hb : (List.ofFn b : Multiset ℂ) = realSegmentComplexString (k+1) (u+k/2-1) +
      realSegmentComplexString (k+1) (v+k/2) := by
    rw [centeredPairParameter_strings hjN]
    unfold u v
    congr 2 <;> ring
  have hlam : (List.ofFn lam : Multiset ℂ) = realSegmentComplexString (k+1+1) (u+s i-1) +
      realSegmentComplexString (k+1+1) (v+s i) := by
    rw [centeredPairParameter_strings hn,hi]
    unfold u v
    congr 2 <;> ring
  obtain ⟨hij',hji'⟩ := realDualExteriorIsolation X s i j (k+1) (1/2) u v (u+k/2) (v+k/2)
    a b lam hiU hjU hgap hs ha hb hlam
  rcases lt_or_gt_of_ne hij with h | h
  · have ht := realDualExteriorProjection X J s (i := i) (j := j) 1 (k+1) (1/2) a b lam hB h
      (by rw [← hiN]; norm_num) hJ hnz hχ hiP hjP hij'
    rw [Nat.add_comm 1 (k+1)] at ht
    exact ht
  · exact realDualExteriorProjection X J s (i := j) (j := i) (k+1) 1 (1/2) b a lam hB h
      (by rw [← hjN,Nat.cast_mul,Nat.cast_ofNat]; ring) hJ hnz hχ hjP hiP hji'

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
