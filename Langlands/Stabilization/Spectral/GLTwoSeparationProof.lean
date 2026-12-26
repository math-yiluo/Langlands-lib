import Langlands.Stabilization.Spectral.GLTwoSeparation
import Langlands.Stabilization.Spectral.GLTwoFamilyProof
import Langlands.Stabilization.Spectral.GLTwoCoefficientProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.CountedSeparationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTermsProof

/-! # Reduction to the unique proper trace for rational GL₂ -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe z

local notation "G₂" => GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ G₂
local notation "w" => GLTwoTransfer.exchange

namespace TwoTraces

private theorem twist_one {M E : Type} [Group M] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ M E) : characterTwist ρ 1 = ρ := by
  ext g x
  simp

set_option maxHeartbeats 6000000 in
private theorem reduce (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ)
    (hξ : B.ξ = 1) (hθ : B.θ = MulEquiv.refl _ ∨ B.θ = GLTwoTransfer.pinned)
    (hk : ∀ f g, B.splitTest f (g, 0) = c * f g)
    (R : ProperFamily b.D B Unit)
    (hL : (R.levi ()).MF = parabolicLeviRationalImage ℚ b.X.p b.X.l)
    (hc : ∀ d ∈ rationalNormalizer Γ (R.levi ()).MF,
      d ∈ (R.levi ()).MF ∨ d * (w)⁻¹ ∈ (R.levi ()).MF) : GLTwoSelected.{z} b h B S c := by
  classical
  obtain ⟨_, _, _, _, hw, hd, huniq, hwgt⟩ :=
    glTwoCoefficient h.heights b (R.P ()) B.θ R.geometric hθ hL (R.proper ()) hc
  let q : RegularClass (R.levi ()) := ⟨⟦⟨w, hw⟩⟧, by rw [hd]; norm_num⟩
  have eq (x : RegularClass (R.levi ())) : x = q := Subtype.ext (huniq x)
  let i : R.Pair := ⟨(), q⟩
  have single (j : R.Pair) : j = i := by
    rcases j with ⟨⟨⟩, x⟩
    rw [eq x]
  let fin : ∀ l, Fintype (RegularClass (R.levi l)) := by
    rintro ⟨⟩
    exact ⟨{q}, fun x => Finset.mem_singleton.mpr (eq x)⟩
  have wi : (R.levi i.1).coefficient i.2.val = 1 / 4 := hwgt
  refine ⟨R, i, fin, hL, single, ⟨hw, rfl⟩, wi, ?_⟩
  intro C R₀ R₁ L hlevel V K hK pairs J f htest label labels s P radius k
  have counts : CountedDiscreteSpectrum b.D.hsmooth B.action := by
    rw [Datum.action, hξ, twist_one]
    exact R₀
  have induced (l) : CountedDiscreteSpectrum b.D.hsmooth
      (characterTwist (R.source h l).ρ B.ξ) := by
    rw [congrArg (characterTwist (R.source h l).ρ) hξ, twist_one]
    exact R₁ l
  obtain ⟨hT, hW, hf, hs, hsum, ha⟩ :=
    countedSeparation R h S C counts induced L hlevel V K hK pairs f htest s
  have hk' : (fun t g => B.splitTest (f t) (g, 0)) = k := funext fun t => funext (hk (f t))
  rw [← hk']
  refine ⟨hT, hW, hf, hs, hsum, ?_⟩
  intro j X rem
  obtain ⟨he, htc, hr, hsep⟩ := ha j
  have hlabel := he hξ
  rw [hlabel] at hsep
  have weight (t : J) : (∑ a : R.Pair, ((R.levi a.1).coefficient a.2.val : ℂ) *
      operatorTrace (R.fibreOp h S j.val L V (hs t) a)) = rem t := by
    rw [Finset.sum_eq_single i (fun a _ ha => (ha (single a)).elim)
      (fun hi => (hi (Finset.mem_univ _)).elim), wi]
    simp [rem, X]
  refine ⟨fun t => htc t i, fun t T W ht hw => (hr t T W ht hw).trans (weight t), ?_⟩
  have hy (t : J) : integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
      (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
      (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
      (SelectedFourier.integrable_shift 1
        (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)) =
    integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
      (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
      (fun g => B.splitTest (f t) (g, 0)) (hs t) := by
    congr 1
    rw [hξ, SelectedFourier.shift_one]
  rw [funext hy, funext weight] at hsep
  exact hsep

end TwoTraces

set_option maxHeartbeats 4000000 in
/-- Realize the two twists with common measured Borels. -/
theorem glTwoSeparation : GLTwoSeparationStatement.{z} := by
  obtain ⟨b, _, _, hc, fam⟩ := glTwoFamily.{0}
  let h : ProperInputs.{0} := ⟨leviHeightAction, inducedRealization, inducedTransfer, standardTerms⟩
  refine ⟨b, h, ?_, ?_⟩
  · let B := Pinned.datum ℚ 2 (by decide)
    obtain ⟨R, hL, _⟩ := fam B rfl (Or.inr rfl)
    refine TwoTraces.reduce b h B _ _ rfl (Or.inr rfl) ?_ R hL (by rw [hL]; exact hc)
    intro f g
    rw [Datum.splitTest_zero,
      show centralDeterminant B.θa = 2 from Pinned.determinant ℚ 2 (by decide)]
    simp
  · intro e
    let B := ordinaryDatum b.D.hG e
    obtain ⟨R, hL, _⟩ := fam B rfl (Or.inl rfl)
    refine TwoTraces.reduce b h B _ _ rfl (Or.inl rfl) ?_ R hL (by rw [hL]; exact hc)
    intro f g
    rw [one_mul]
    exact ordinaryDatum.splitTest_zero b.D.hG e f g

end Langlands.Stabilization.Spectral
