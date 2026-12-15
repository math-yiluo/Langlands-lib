import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentComplexStrings

/-! # Exterior counts forced by two block spectra -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open private spectralString negativeWeightSum negativeWeightSum_const negativeWeightSum_nonneg from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationWeights

/-- The two unperturbed real strings, with multiplicity. -/
def realDiagonalStrings (r : ℕ) (b t : ℝ) : Multiset ℝ :=
  spectralString r (b+t) 0 + spectralString r (b-t) 0

open Langlands.LocalFactor.Archimedean Langlands.Classification.SegmentProductCuspidalEmbedding

/-- Supply a second identical string for a character block. -/
def realDiagonalPadding (k : ℕ) (z : ℂ) (d : RealBlock) : Multiset ℝ :=
  match d with
  | .character _ => spectralString (k+1) (realSegmentComplexHead k z d).re 0
  | .induced _ => 0

private theorem complexString_re (r : ℕ) (z : ℂ) :
    (realSegmentComplexString r z).map Complex.re = spectralString r z.re 0 := by
  rw [realSegmentComplexString,← ofFn_multiset_eq_sum, Multiset.map_coe, List.map_ofFn]
  simp [spectralString, Function.comp_def]

theorem realDiagonalStrings_block (k : ℕ) (z : ℂ) (d : RealBlock) :
    (realSegmentBlockSpectrum k z d).map Complex.re + realDiagonalPadding k z d =
      realDiagonalStrings (k+1) (realSegmentComplexHead k z d).re (realDiscreteParameter d) := by
  cases d <;> simp [realSegmentBlockSpectrum,realDiagonalPadding,realDiagonalStrings,
    realDiscreteParameter,complexString_re,Complex.div_ofNat_re]
/-- Possible real supports for a single block after tensoring. `P` and `D` count
ordinary and dual exterior entries respectively. Padding allows the second
string to be supplied as an unchanged string in the character case. -/
def RealDiagonalWeightSpectrum (r m : ℕ) (b t : ℝ) (P D : ℕ) (S : Multiset ℝ) : Prop :=
  ∃ w v : Fin r → ℝ, Antitone w ∧ Antitone v ∧ (∀ i, -(m : ℝ) ≤ w i ∧ v i ≤ m) ∧
    negativeWeightSum w + negativeWeightSum v ≤ D ∧
    (∑ i, w i) + (∑ i, v i) = (P : ℝ) - D ∧
    S = spectralString r (b+t) w + spectralString r (b-t) v

/-- The target spectrum, even after padding the second block, forces every
ordinary and dual exterior entry into the raised block. -/
def RealDiagonalWeightSpectrumStatement : Prop :=
  ∀ (r s m : ℕ) (b b' t u : ℝ), 0 < r → 0 < s → 0 ≤ u → u ≤ t → |b-b'| ≤ t-u →
  ∀ (P D P' D' : ℕ), P + P' = r*m → D + D' = r*m →
  ∀ (S T : Multiset ℝ), S + T = realDiagonalStrings r b t + realDiagonalStrings s b' u →
    RealDiagonalWeightSpectrum r m b (t+m) P D S →
    RealDiagonalWeightSpectrum s m b' u P' D' T → P' = 0 ∧ D' = 0

theorem realDiagonalWeightSpectrum : RealDiagonalWeightSpectrumStatement := by
  rintro r s m b b' t u hr hs hu hut hb P D P' D' hP hD S T h
    ⟨w,v,hw,_,hwv,hn,ht,hS⟩ ⟨x,y,hx,hy,hxy,hn',ht',hT⟩
  have hp : (P : ℝ) + P' = (r : ℝ)*m := by exact_mod_cast hP
  have hd : (D : ℝ) + D' = (r : ℝ)*m := by exact_mod_cast hD
  have ha := realSegmentTranslationWeights r s hr hs b b' t u m 0 hu hut hb (by positivity)
    (Or.inl rfl) w v x y hw hx hy hwv (fun j => (hxy j).1) (by linarith) (by linarith) (by
      rw [hS,hT,realDiagonalStrings,realDiagonalStrings,← add_assoc b t,sub_add_eq_sub_sub] at h
      rw [add_zero,sub_zero]
      exact (Eq.trans (show _ = spectralString r (b+t+m) w + spectralString r (b-t-m) v +
        (spectralString s (b'+u) x + spectralString s (b'-u) y) from by ac_rfl) (h.trans (by ac_rfl))))
  have hv : negativeWeightSum w = (r : ℝ)*m := negativeWeightSum_const (by positivity) (fun i => (ha.1 i).1)
  have hd' : D' = 0 := by
    have : (D' : ℝ) = 0 := by linarith [negativeWeightSum_nonneg v, Nat.cast_nonneg (α := ℝ) D']
    exact_mod_cast this
  rw [hd'] at ht'
  simp only [show x = 0 from funext (fun j => by simpa using (ha.2 j).1),
    show y = 0 from funext (fun j => (ha.2 j).2), Pi.zero_apply,Finset.sum_const_zero,
    Nat.cast_zero,sub_zero,add_zero] at ht'
  exact ⟨by exact_mod_cast ht'.symm,hd'⟩

#check RealDiagonalWeightSpectrumStatement
end Langlands.NormalizedIntertwining.Archimedean
