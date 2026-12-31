import Langlands.Stabilization.Spectral.GLTwoFixed
import Langlands.Stabilization.Spectral.FixedSeparationProof
import Langlands.Stabilization.Spectral.GLTwoTraceProof

/-! # The fixed-label coefficient of rational GL₂ -/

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

set_option maxHeartbeats 6000000 in
private theorem fixedExchange (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ)
    (hξ : B.ξ = 1) (H : GLTwoTraceFormula.{z} b h B S c) :
    GLTwoFixedFormula.{z} b h B S c := by
  classical
  obtain ⟨R, i, fin, hL, single, hw, wi, tor, hc, _, _⟩ := H
  let := fin
  let m₀ := (inferInstance : Fintype Unit)
  obtain ⟨_, m, n, hs⟩ := fixedSeparation.{0,0,z} R
  have em : m = m₀ := Subsingleton.elim _ _
  have en : n = fin := Subsingleton.elim _ _
  subst m n
  refine ⟨R, i, fin, hL, single, hw, wi, hc, ?_⟩
  intro L V s J f htest P k
  obtain ⟨he, hT, hW, hf, hslice, ht, hX, hinv, hsep⟩ :=
    (hs (fun l => (tor l).2.2.1)).2 S L V s f htest
  have hk' : (fun t g => B.splitTest (f t) (g, 0)) = k := funext fun t => funext (hc (f t))
  rw [← hk']
  refine ⟨hT, hW, hf, hslice, ?_⟩
  intro X rem
  have weight (t : J) : R.orbitSum h S s L.L V (hslice t) = rem t := by
    unfold ProperFamily.orbitSum
    rw [Finset.sum_eq_single i (fun a _ ha => (ha (single a)).elim)
      (fun hi => (hi (Finset.mem_univ _)).elim)]
    have hw' := properCoefficient (R.P i.1) B.θ i.2 i.2.val.out (Quotient.out_eq i.2.val)
    have eq : ((R.levi i.1).coefficient i.2.val : ℂ) =
        (LeviWeyl.orbitSize (R.P i.1) : ℂ) * (arthurWeight (R.P i.1) B.θ i.2.rep : ℂ) := by
      rw [hw'.1, (hw'.2 leviWeylCount).2, Complex.ofReal_mul, Complex.ofReal_natCast]
      rfl
    rw [← eq, wi]
    simp [rem, X]
  refine ⟨ht, fun t => hX t i, fun t T W hT' hW' => ?_, ?_⟩
  · have E := hinv t T W hT' hW'
    exact ⟨E.1, E.2.trans (weight t)⟩
  rw [he hξ] at hsep
  have hy (t : J) : integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
      (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
      (SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)))
      (SelectedFourier.integrable_shift 1
        (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hslice t)) =
    integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
      (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
      (fun g => B.splitTest (f t) (g, 0)) (hslice t) := by
    congr 1
    rw [hξ, SelectedFourier.shift_one]
  rw [funext hy, funext weight] at hsep
  exact hsep


set_option maxHeartbeats 3200000 in
/-- Both normalizations use the same measured Borels and induction inputs. -/
theorem glTwoFixed : GLTwoFixedStatement.{z} := by
  obtain ⟨b, h, pin, ord⟩ := glTwoTrace.{z}
  refine ⟨b, h, ?_, fixedExchange b h _ _ _ rfl pin, fun e => fixedExchange b h _ _ _ rfl (ord e)⟩
  let : FiniteDimensional ℝ (RealCharacterDual ℚ G₂) :=
    (Pinned.determinantLine ℚ 2 (by decide)).symm.finiteDimensional
  exact ⟨(Pinned.determinantLine ℚ 2 (by decide)).toContinuousLinearEquiv⟩

end Langlands.Stabilization.Spectral
