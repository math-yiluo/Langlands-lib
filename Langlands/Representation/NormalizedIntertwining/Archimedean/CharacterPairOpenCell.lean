import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentPairExchangedOpenCell
import Langlands.Global.Factors.CuspidalPairPartialGammaGlobalReduction

/-!
# Open-cell continuation for two determinant characters

The regularized integral continues in either order of the block sizes. Exchanging
and inverting both characters preserves the character quotient and its Gamma factor.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean Langlands.RankinSelberg
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open Langlands.Global.CuspidalPairPartialGammaGlobal
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock)

variable {K : Type} [RCLike K] [MeasurableSpace K]

/-- Boundary continuation of a scalar family in either order of the block sizes. -/
def SegmentPairProductOpenCellFor (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ) : Prop :=
  ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
    (g : GeneralLinear (r + t + 2) K) (f : ℂ → GeneralLinear (r + t + 2) K → ℂ),
    let S := Matrix (Fin ((r + 1) + (t + 1))) (Fin ((r + 1) + (t + 1))) K
    let e := GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)
    ContDiffOn ℝ ∞ (fun z : ℂ × S => unitsExtension (fun M => f z.1 (e.symm M)) z.2)
      (univ ×ˢ {M | IsUnit M}) →
    (∀ h, Differentiable ℂ (fun u => f u h)) →
    (∀ u (b : (blockShape r t).parabolic K) h, f u (b.val * h) =
      (twistUnitCharacter p (((t : ℂ) + 1) / 2)
        (determinant (levi₁ ((blockShape r t).leviProjection K b))) : ℂ) *
      (twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2)
        (determinant (levi₂ ((blockShape r t).leviProjection K b))) : ℂ) * f u h) →
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
        Integrable (fun X => f u (openCellWeyl K r t * openCellUnipotent K r t X * g))
          (rectangularMeasure μ (t + 1) (r + 1)) ∧
        H u = segmentPairRegularizer D r t u *
          ∫ X, f u (openCellWeyl K r t * openCellUnipotent K r t X * g)
            ∂(rectangularMeasure μ (t + 1) (r + 1))

/-- The two-block open-cell integral for sign and angular characters has an entire
continuation after multiplication by the low boundary product. -/
def CharacterPairOpenCellStatement : Prop :=
  (∀ (p q : RealCharacterData) (r t : ℕ),
    SegmentPairProductOpenCellFor r t p.character.toMonoidHom q.character.toMonoidHom
      (p.exponent - q.exponent) (realPairKernel (.character p) (.character q))) ∧
  (∀ (p q : ComplexCharacterData) (r t : ℕ),
    SegmentPairProductOpenCellFor r t p.character.toMonoidHom q.character.toMonoidHom
      (p.exponent - q.exponent) (complexPairKernel p q))

private theorem productOpenCell [BorelSpace K] [MeasurableAdd₂ K]
    (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ)
    (h : SegmentPairOpenCellContinuationFor r t p q shift D)
    (h' : SegmentPairOpenCellContinuationFor t r q⁻¹ p⁻¹ shift D) :
    SegmentPairProductOpenCellFor r t p q shift D := by
  intro μ hμ g f
  dsimp only
  intro hs hd hp
  by_cases htr : t ≤ r
  · exact h htr (rectangularMeasure μ (t + 1) (r + 1)) g f hs hd hp
  · exact segmentPairExchangedOpenCell r t p q shift D (le_of_lt (lt_of_not_ge htr)) h'
      μ g f hs hd hp

private theorem realKernel_exchange_inverse (p q : RealCharacterData) :
    realPairKernel (.character q.inverse) (.character p.inverse) =
      realPairKernel (.character p) (.character q) := by
  funext z
  simp only [realPairKernel, dualBlock, RealBlock.tensor, RealCharacterData.inverse_inverse]
  rw [realCharacterData_mul_comm q.inverse p]

private theorem complexKernel_exchange_inverse (p q : ComplexCharacterData) :
    complexPairKernel q.inverse p.inverse = complexPairKernel p q := by
  funext z
  rw [complexPairKernel, complexPairKernel, ComplexCharacterData.inverse_inverse,
    complexCharacterData_mul_comm q.inverse p]

theorem characterPairOpenCell : CharacterPairOpenCellStatement := by
  constructor
  · intro p q r t
    apply productOpenCell _ _ _ _ _ _ (segmentPairOpenCellContinuation.1 p q r t)
    have h := segmentPairOpenCellContinuation.1 q.inverse p.inverse t r
    have he : q.inverse.exponent - p.inverse.exponent = p.exponent - q.exponent := by
      change -q.exponent - -p.exponent = _
      ring
    rw [he, realKernel_exchange_inverse p q] at h
    exact h
  · intro p q r t
    apply productOpenCell _ _ _ _ _ _ (segmentPairOpenCellContinuation.2 p q r t)
    have h := segmentPairOpenCellContinuation.2 q.inverse p.inverse t r
    have he : q.inverse.exponent - p.inverse.exponent = p.exponent - q.exponent := by
      change -q.exponent - -p.exponent = _
      ring
    rw [he, complexKernel_exchange_inverse p q] at h
    exact h

end Langlands.NormalizedIntertwining.Archimedean
