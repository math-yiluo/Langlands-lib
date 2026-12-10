import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientParameters

/-!
# L-factors of centered segment parameters

The decreasing lists of twists that parametrize the segment quotients
give the two scalar boundary products for their block swap.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock)

/-- The decreasing offsets of a segment of length `k + 1` centered at zero. -/
def centeredSegmentOffset (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  -(k : ℝ) / 2 + k - (j : ℕ)

/-- The relation between the two shifts of the pair L-factor denominator `P`
and the boundary products of the singleton reciprocal factor `D`. -/
def SegmentPairLFactorCancellation (P D : ℂ → ℂ) (r s : ℕ) : Prop :=
  ∀ u, P u * segmentPairReducedDenominator D r s u =
    P (1 + u) * segmentPairRegularizer D r s u

/-- The centered segment lists have the scalar cancellation over both
archimedean fields. -/
def DiscreteSeriesSegmentPairFactorsStatement : Prop :=
  (∀ (p q : RealBlock) (r s : ℕ),
    let ps := LeviTensor.realTwistedList (fun _ => p)
      (fun j => (centeredSegmentOffset r j : ℂ))
    let qs := LeviTensor.realTwistedList (fun _ => q)
      (fun j => (centeredSegmentOffset s j : ℂ))
    SegmentPairLFactorCancellation (realPairLFactor ps (qs.map dualBlock)).denominator
      (realPairKernel p q) r s) ∧
  (∀ (p q : ComplexCharacterData) (r s : ℕ),
    let ps := LeviTensor.complexTwistedList (fun _ => p)
      (fun j => (centeredSegmentOffset r j : ℂ))
    let qs := LeviTensor.complexTwistedList (fun _ => q)
      (fun j => (centeredSegmentOffset s j : ℂ))
    SegmentPairLFactorCancellation
      (complexPairLFactor ps (qs.map ComplexCharacterData.inverse)).denominator
      (complexPairKernel p q) r s)

private theorem pairKernelProduct_centeredSegments {α : Type}
    (L : α → α → ℂ → ℂ) (tw : ℝ → α → α)
    (htw : ∀ p q a b z, L (tw a p) (tw b q) z = L p q (z + (a : ℂ) - b))
    (p q : α) (r s : ℕ) (u : ℂ) :
    pairKernelProduct L (List.ofFn fun i => tw (centeredSegmentOffset r i) p)
      (List.ofFn fun j => tw (centeredSegmentOffset s j) q) u =
      ∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (s + 1),
        L p q (u - ((r : ℂ) + (s : ℂ)) / 2 + ((i + j : ℕ) : ℂ)) := by
  simp only [pairKernelProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply, htw]
  rw [← Fin.prod_univ_eq_prod_range]
  refine (Equiv.prod_comp Fin.revPerm _).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hi : (i.rev : ℕ) + (i : ℕ) = r := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  have hi' : (i.rev.val : ℂ) + (i.val : ℂ) = (r : ℂ) := by exact_mod_cast hi
  simp only [Fin.revPerm_apply, centeredSegmentOffset, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_natCast,
    Nat.cast_add]
  congr 1
  rw [← hi']
  ring

private theorem pairKernelProduct_centeredCancellation {α : Type}
    (L : α → α → ℂ → ℂ) (tw : ℝ → α → α)
    (htw : ∀ p q a b z, L (tw a p) (tw b q) z = L p q (z + (a : ℂ) - b))
    (p q : α) (r s : ℕ) :
    SegmentPairLFactorCancellation
      (pairKernelProduct L (List.ofFn fun i => tw (centeredSegmentOffset r i) p)
        (List.ofFn fun j => tw (centeredSegmentOffset s j) q)) (L p q) r s := by
  intro u
  simp only [pairKernelProduct_centeredSegments L tw htw, segmentPairRegularizer,
    segmentPairReducedDenominator]
  have h := discreteSeriesSegmentPairScalarCancellation ℂ
    (fun i => L p q (u - ((r : ℂ) + (s : ℂ)) / 2 + (i : ℂ))) r s
  rw [h]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  congr 1
  push_cast
  ring

theorem discreteSeriesSegmentPairFactors : DiscreteSeriesSegmentPairFactorsStatement := by
  constructor
  · intro p q r s
    dsimp only [SegmentPairLFactorCancellation, LeviTensor.realTwistedList]
    intro u
    simp only [RealComplexTwist.realBlockComplexTwist_ofReal,
      realPairLFactor_denominator_eq_kernel]
    exact pairKernelProduct_centeredCancellation realPairKernel realBlockTwist
      realPairKernel_twist p q r s u
  · intro p q r s
    dsimp only [SegmentPairLFactorCancellation, LeviTensor.complexTwistedList]
    intro u
    simp only [complexPairLFactor_denominator_eq_kernel]
    exact pairKernelProduct_centeredCancellation complexPairKernel complexCharacterTwist
      complexPairKernel_twist p q r s u

end Langlands.NormalizedIntertwining.Archimedean
