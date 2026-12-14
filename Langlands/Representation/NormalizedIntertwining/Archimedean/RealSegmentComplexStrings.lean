import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentSupportCharacter
import Langlands.Algebra.MultisetOfFn

/-! # Complex parameter strings for translated real segments -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.LocalFactor.Archimedean LeviTensor RealComplexTwist
open Langlands.Classification.SegmentProductCuspidalEmbedding
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A descending complex string, counted with multiplicity. -/
def realSegmentComplexString (r : ℕ) (b : ℂ) : Multiset ℂ :=
  ∑ j : Fin r, ({b - j.val} : Multiset ℂ)

/-- Include the imaginary part of the discrete parameter in the upper endpoint. -/
def realSegmentComplexHead (k : ℕ) (x : ℂ) (d : RealBlock) : ℂ :=
  (match d with | .character c => c.exponent | .induced c => c.exponent) + x + k / 2

/-- A real character gives one string. A discrete series of rank two gives two. -/
def realSegmentBlockSpectrum (k : ℕ) (x : ℂ) (d : RealBlock) : Multiset ℂ :=
  let b := realSegmentComplexHead k x d
  match d with
  | .character _ => realSegmentComplexString (k+1) b
  | .induced c => realSegmentComplexString (k+1) (b + (c.weight : ℂ) / 2) +
      realSegmentComplexString (k+1) (b - (c.weight : ℂ) / 2)

private theorem support_ofFn {a : ℕ} (f : Fin a → RealBlock) :
    (realExponentSupport (List.ofFn f) : Multiset ℂ) = ∑ i, (realBlockSupport (f i) : Multiset ℂ) := by
  induction a with
  | zero => simp [realExponentSupport]
  | succ a ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => f i.succ), List.ofFn_succ]
    simp only [realExponentSupport,List.flatMap_cons,Multiset.coe_add]

private theorem block_spectrum (k : ℕ) (x : ℂ) (d : RealBlock) (hd : IsRealUnitaryDiscreteBlock d) :
    (∑ j : Fin (k+1), (realBlockSupport (realBlockComplexTwist
      (((k : ℝ) / 2 - (j.val : ℝ) : ℝ) + x) d) : Multiset ℂ)) = realSegmentBlockSpectrum k x d := by
  cases d with
  | character c =>
    apply Finset.sum_congr rfl
    intro j _
    change ({c.exponent + (((k : ℝ) / 2 - (j.val : ℝ) : ℝ) + x)} : Multiset ℂ) =
      {c.exponent + x + k / 2 - j.val}
    push_cast
    congr 1
    ring
  | induced c =>
    have hw : 0 < c.weight := hd.2
    simp only [realSegmentBlockSpectrum, realSegmentComplexString, realSegmentComplexHead, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let y := c.exponent + (((k : ℝ) / 2 - (j.val : ℝ) : ℝ) + x)
    change ({y + (c.weight.natAbs : ℂ) / 2} : Multiset ℂ) + {y - (c.weight.natAbs : ℂ) / 2} = _
    have hcast : (c.weight.natAbs : ℂ) = c.weight := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hw]
    rw [hcast]
    unfold y
    push_cast
    congr 2 <;> ring

theorem realSegmentComplexHead_re (k : ℕ) (x : ℂ) (d : RealBlock) (hd : IsRealUnitaryDiscreteBlock d) :
    (realSegmentComplexHead k x d).re = x.re + k / 2 := by
  have he := hd.1
  cases d with
  | character c =>
    change c.exponent.re = 0 at he
    simp [realSegmentComplexHead, he]
  | induced c =>
    change c.exponent.re = 0 at he
    simp [realSegmentComplexHead, he]

variable {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℂ) (d : Fin m → RealBlock)

theorem realSegmentExponentSupport_sum (hd : ∀ i, IsRealUnitaryDiscreteBlock (d i)) :
    (realSegmentExponentSupport k x d : Multiset ℂ) = ∑ i, realSegmentBlockSpectrum (k i) (x i) (d i) := by
  unfold realSegmentExponentSupport realTwistedList
  rw [support_ofFn, ← Equiv.sum_comp (segmentPosition k), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← block_spectrum (k i) (x i) (d i) (hd i)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  unfold segmentParameter
  rw [Equiv.symm_apply_apply]

variable (n : Fin m → ℕ) (δ : ∀ i, Block ℝ (n i + 1)) (J : Blocks ℝ (segmentBlockShape n k))

/-- Equality of the complex strings with the proposed parameter suffices in all orders. -/
def RealSegmentComplexStringsStatement : Prop :=
  (∀ i, (δ i).IsIrreducibleAdmissible) →
  (∀ i, IsRealLanglandsParameter (δ i) [d i]) → (∀ i, IsRealUnitaryDiscreteBlock (d i)) →
  (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
  ∀ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin (∑ i, (k i + 1) * (n i + 1))))
    (hσ : Function.Involutive σ) (lam : Fin (∑ i, (k i + 1) * (n i + 1)) → ℂ),
    (∑ i, realSegmentBlockSpectrum (k i) (x i) (d i)) = (∑ j, ({lam j} : Multiset ℂ)) →
    HasSpecifiedInfinitesimalCharacter (glReal (∑ i, (k i + 1) * (n i + 1))) (realInducedPairModule
      (permutedBlocks (B := segmentBlockShape n k) ρ J) (permutedParameter (B := segmentBlockShape n k) ρ x)).lieAction
      (realPairedNormalizedCharacter σ hσ lam)

theorem realSegmentComplexStrings : RealSegmentComplexStringsStatement k x d n δ J := by
  intro hδ hd hu hJ ρ σ hσ lam h
  apply realSegmentSupportCharacter n k δ J x d
    (fun i => ⟨hδ i, realDiscreteParameter (d i), d i, hd i, hu i, rfl⟩) hd hJ ρ σ hσ lam
  rw [← Multiset.coe_eq_coe, realSegmentExponentSupport_sum k x d hu, ofFn_multiset_eq_sum]
  exact h

#check RealSegmentComplexStringsStatement
end Langlands.NormalizedIntertwining.Archimedean
