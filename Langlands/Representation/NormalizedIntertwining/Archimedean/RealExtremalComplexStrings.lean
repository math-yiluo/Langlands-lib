import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentComplexStrings
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairSegmentTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedSegmentTranslation

/-! # The complex strings of the retained extremal character -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Automorphic.ComplexPlaceParameter
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem complex_string_sum {n p m r s k : ℕ} (B : BlockShape n) (c : Fin B.length → ℂ)
    (v : TranslationTensorIndex n p m) (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))
    (pad : Fin k → Multiset ℂ) :
    (∑ i, ({realSegmentTranslationParameter B c v i} : Multiset ℂ)) + (∑ i, pad i) =
      ∑ i, Sum.elim (fun j => ({c (blockIndex B j) + (realSegmentStringWeight E v i : ℂ) - rho n j} : Multiset ℂ))
        pad (E i) := by
  let f := Sum.elim (fun i => ({realSegmentTranslationParameter B c v i} : Multiset ℂ)) pad
  have h := Equiv.sum_comp E f
  rw [Fintype.sum_sum_type f] at h
  refine h.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold realSegmentStringWeight f
  rw [Function.comp_apply]
  cases E i <;> rfl

variable {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
namespace PairTranslation
open private pos0 pos1 pos2 pos3 weight from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairSegmentTranslation
variable (both : Bool) (m : ℕ) (b b' : ℂ) (t u : ℝ)
local notation "B" => shape hr hs
local notation "N" => (2 * (r+s))
local notation "v₀" => (fun _ : Fin m => (first (r := r) (s := s) both, last (r := r) (s := s) both))

/-- Diagonal character on the four blocks before the extremal correction. -/
def diagonal (r s : ℕ) (both : Bool) (m : ℕ) (b b' : ℂ) (t u : ℝ) : Fin 4 → ℂ :=
  let a' : ℝ := if both then m else 0
  ![b-t-m+s+1/2, b'-u-a'+1/2, b'+u+a'-s+1/2, b+t+m-r-s+1/2]
local notation "c" => diagonal r s both m b b' t u

/-- The parameter after the extremal correction for the four-block flag. -/
def parameter := realSegmentTranslationParameter B c v₀

theorem parameter_spectrum :
    (∑ i, ({parameter hr hs both m b b' t u i} : Multiset ℂ)) =
    realSegmentComplexString r (b+t) + realSegmentComplexString r (b-t) +
      (realSegmentComplexString s (b'+u) + realSegmentComplexString s (b'-u)) := by
  have h := complex_string_sum B c v₀ (strings hr hs) (fun _ => 0)
  rw [weight hr hs both m, Finset.sum_const_zero, add_zero] at h
  refine h.trans ?_
  rw [show realSegmentComplexString r (b+t) + realSegmentComplexString r (b-t) +
      (realSegmentComplexString s (b'+u) + realSegmentComplexString s (b'-u)) =
      realSegmentComplexString r (b+t) + (realSegmentComplexString s (b'+u) +
        (realSegmentComplexString s (b'-u) + realSegmentComplexString r (b-t))) by ac_rfl]
  simp only [RealSegmentStringIndex, Fintype.sum_sum_type, realSegmentComplexString]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 3 j.rev)) + Complex.ofReal (-(m : ℝ)) - rho N ((B).index 3 j.rev)} : Multiset ℂ) = {b+t-j.val}
    rw [blockIndex_index B 3 j.rev, rho, pos3 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 2 j.rev)) + Complex.ofReal (-(if both then (m : ℝ) else 0)) - rho N ((B).index 2 j.rev)} : Multiset ℂ) = {b'+u-j.val}
    rw [blockIndex_index B 2 j.rev, rho, pos2 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 1 j.rev)) + Complex.ofReal ((if both then (m : ℝ) else 0)) - rho N ((B).index 1 j.rev)} : Multiset ℂ) = {b'-u-j.val}
    rw [blockIndex_index B 1 j.rev, rho, pos1 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 0 j.rev)) + Complex.ofReal ((m : ℝ)) - rho N ((B).index 0 j.rev)} : Multiset ℂ) = {b-t-j.val}
    rw [blockIndex_index B 0 j.rev, rho, pos0 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
end PairTranslation

namespace MixedTranslation
open private pos0 pos1 pos2 weight from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedSegmentTranslation
variable (m : ℕ) (b b' : ℂ) (t : ℝ)
local notation "B" => shape hr hs
local notation "N" => (r+s+r)
local notation "v₀" => (fun _ : Fin m => (first (r := r) (s := s), last (r := r) (s := s)))

/-- Diagonal character on the three blocks before the extremal correction. -/
def diagonal (r s m : ℕ) (b b' : ℂ) (t : ℝ) : Fin 3 → ℂ :=
  ![b-t-m+s/2+1/2, b'-s/2+1/2, b+t+m-r-s/2+1/2]
local notation "c" => diagonal r s m b b' t

def parameter := realSegmentTranslationParameter B c v₀

theorem parameter_spectrum :
    (∑ i, ({parameter hr hs m b b' t i} : Multiset ℂ)) =
    realSegmentComplexString r (b+t) + realSegmentComplexString r (b-t) + realSegmentComplexString s b' := by
  have h := complex_string_sum B c v₀ (strings hr hs) (fun _ => 0)
  rw [weight hr hs m, Finset.sum_const_zero, add_zero] at h
  refine h.trans ?_
  rw [show realSegmentComplexString r (b+t) + realSegmentComplexString r (b-t) + realSegmentComplexString s b' =
      realSegmentComplexString r (b+t) + (realSegmentComplexString s b' +
        (0 + realSegmentComplexString r (b-t))) by rw [zero_add]; ac_rfl]
  simp only [RealSegmentStringIndex, Fintype.sum_sum_type, realSegmentComplexString]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 2 j.rev)) + Complex.ofReal (-(m : ℝ)) - rho N ((B).index 2 j.rev)} : Multiset ℂ) = {b+t-j.val}
    rw [blockIndex_index B 2 j.rev, rho, pos2 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 1 j.rev)) + Complex.ofReal (-(0 : ℝ)) - rho N ((B).index 1 j.rev)} : Multiset ℂ) = {b'-j.val}
    rw [blockIndex_index B 1 j.rev, rho, pos1 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
  · exact Finset.sum_const_zero
  · apply Finset.sum_congr rfl
    intro j _
    change ({c (blockIndex B ((B).index 0 j.rev)) + Complex.ofReal ((m : ℝ)) - rho N ((B).index 0 j.rev)} : Multiset ℂ) = {b-t-j.val}
    rw [blockIndex_index B 0 j.rev, rho, pos0 hr hs j.rev]
    congr 1
    simp [diagonal]
    ring
end MixedTranslation

/-- The two flag calculations give the complex strings with all translation shifts removed. -/
def RealExtremalComplexStringsStatement (m : ℕ) (b b' : ℂ) (t u : ℝ) : Prop :=
  let outer := realSegmentComplexString r (b+t) + realSegmentComplexString r (b-t)
  (∀ both, (∑ i, ({PairTranslation.parameter hr hs both m b b' t u i} : Multiset ℂ)) =
    outer + (realSegmentComplexString s (b'+u) + realSegmentComplexString s (b'-u))) ∧
  (∑ i, ({MixedTranslation.parameter hr hs m b b' t i} : Multiset ℂ)) = outer + realSegmentComplexString s b'

theorem realExtremalComplexStrings (m : ℕ) (b b' : ℂ) (t u : ℝ) :
    RealExtremalComplexStringsStatement hr hs m b b' t u :=
  ⟨fun both => PairTranslation.parameter_spectrum hr hs both m b b' t u,
   MixedTranslation.parameter_spectrum hr hs m b b' t⟩

#check RealExtremalComplexStringsStatement
end Langlands.NormalizedIntertwining.Archimedean
