import Langlands.Endoscopy.CoTempered.DiagramNormalization
import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsProof
import Langlands.Endoscopy.Parameter.TemperedProduct
import Langlands.LocalFactor.Inductive.SystemInductionCorrectionProof
import Langlands.Weil.Representation.DualClasses

/-! # Comparing the two graded multipliers by induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology Parameter Parameter.LocalKind GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart Langlands.Endoscopy.LocalFactor

universe u g
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)
  (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ))
  (A : ARep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (R : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)

private theorem mixed_dimension : GradedPair.dimension F E (mixedPair A Y) = m * n := by
  change (FiniteRepresentation.dual (geometricPair.{u,u} F E
    (tensorL (associatedArtinRep A) (dualL Y))).toFiniteRepresentation).rank = _
  rw [FiniteRepresentation.rank_dual]
  change Module.finrank ℂ (ULift.{u} (Fin (m * n) → ℂ)) = _
  rw [ULift.moduleEquiv.finrank_eq]
  simp

private theorem pairL_eq (a : Pair.{u,u} F E) (Φ : GeometricFrobenius F E) (t : ℂ) :
    pairL F E a Φ t = (pairDenominator F E a Φ t)⁻¹ := rfl

set_option maxHeartbeats 800000 in
private theorem induced_mixed_eq (s : ℂ) :
    inducedMixed μ A Y s = (fieldLambda μ ν : ℂ) ^ (m * n) *
      mixedFactor A Y (traceCharacter F (baseExtension F) E bot_le ψ) ν.val s := by
  let z := normalizedSystem.{u,u} F
  let K := baseExtension F
  let Φ := parameterFrobenius F K
  let Ψ := parameterFrobenius F E
  let a := mixedPair A Y
  let b := GradedPair.induced F K E bot_le a
  have he := GradedPair.epsilon_induced F K E bot_le z.val.1 z.val.2 z.property ψ μ ν Φ Ψ
    (Inductive.systemInductionCorrection F) inducedPairFactors a s
  have hl (t : ℂ) : pairL F K b.pair Φ t = pairL F E a.pair Ψ t := by
    rw [pairL_eq, pairL_eq]
    exact congrArg Inv.inv (inducedPairFactors F K E bot_le a.pair a.cont Φ Ψ t).1
  have hw : b.weight = 1 := rfl
  change modifiedGamma F K z.val.1 z.val.2 z.property ψ μ.val b.pair b.cont Φ (b.weight * s) =
    _ * modifiedGamma F E z.val.1 z.val.2 z.property (traceCharacter F K E bot_le ψ) ν.val
      a.pair a.cont Ψ s
  rw [hw, Nat.cast_one, one_mul]
  unfold modifiedGamma arthurGamma
  rw [hl, hl]
  change (GradedPair.epsilon F K z.val.1 z.val.2 z.property ψ μ Φ b s : ℂ) * _ / _ = _
  rw [he, Units.val_mul, Units.val_pow_eq_pow_val, mixed_dimension, mul_assoc, mul_div_assoc]
  rfl

private theorem multiplier_eq (I : InversionFields ψ) (s : ℂ) :
    gradedMultiplier μ A Y R I s = commonMultiplier μ ν R I (m * n) s *
      mixedFactor A Y (traceCharacter F (baseExtension F) E bot_le ψ) ν.val s := by
  unfold gradedMultiplier commonMultiplier
  rw [induced_mixed_eq μ ν, mul_inv_rev, inv_inv]
  ac_rfl

private theorem twice_tendsto : Tendsto (fun s : ℂ => 2 * s) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun s : ℂ => 2 * s) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero two_ne_zero (show s ≠ 0 from hs)

/-- The two multipliers factor identically, with all factors nonzero on a punctured disc. -/
theorem diagramNormalization : DiagramNormalizationStatement.{u,g} := by
  intro p hp F E ψ μ ν m n d A Y Z R G M M₀ _ _ _ _ _ _ _ P P₀ w w₀ I hw a b common ψE num den
  have h (s : ℂ) : a s = common s * num s ∧ b s = common s * den s := by
    refine ⟨multiplier_eq μ ν A Y R (I w.rep) s, ?_⟩
    dsimp only [b]
    rw [← hw]
    exact multiplier_eq μ ν A Z R (I w.rep) s
  refine ⟨h, ?_⟩
  filter_upwards [twice_tendsto.eventually (normalizedGamma_eventually_ne_zero.{u,u} R ψ μ.val 0),
    normalizedGamma_eventually_ne_zero.{u,u} (tensorL (associatedArtinRep A) (dualL Y)) ψE ν.val 0,
    normalizedGamma_eventually_ne_zero.{u,u} (tensorL (associatedArtinRep A) (dualL Z)) ψE ν.val 0]
    with s hr hy hz
  refine ⟨(h s).1, (h s).2, ?_, hy, hz⟩
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero _))
    (pow_ne_zero _ (Units.ne_zero _))) hr

end Langlands.Endoscopy.CoTempered.MainDiagram
