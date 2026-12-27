import Langlands.Stabilization.Local.LeviSeries
import Langlands.Stabilization.Local.EllipticSeries
import Langlands.Stabilization.Local.IsotypicSeries
import Langlands.Stabilization.Local.HeightDecay

/-! # The normalized Levi spectrum of a sum of compact pieces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Local.LeviConvergence

open Spectral LeviPeak

/-- Sum the traces of the pieces on one isotypic part, retaining multiplicity. -/
def entries {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M} {A : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hM A) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F M) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (U : E ≃ₗᵢ[ℂ] E) (v : ℕ → CompactTest F M) (j : isotypicParts ρ hρ) (p : A) : ℂ :=
  ∑' i, IsotypicSeries.block B hρ hm U j.val (v i) p

/-- A derivative criterion for X.7.3 and the isotypic expansion of the
Fourier transform at all labels on one conull set. -/
def Statement : Prop :=
  HeightDecay.Statement.{0} → IsotypicSeries.Statement.{0,0} → EllipticSeries.Statement →
  HeightFibre.Statement → CompactSpectrum.Statement → LeviSeries.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    (K : AdelicLevels F M) (V : Finset (FinitePlace F))
    (h : Cut L) (v : ℕ → D.Test) (s : ℕ → Set L.A),
    (∀ n, MeasurableSet (s n)) → (∃ C : ℝ, ∀ n, volume (s n) ≤ ENNReal.ofReal C) →
    (∀ X, {n | X ∈ s n}.Finite) → (∀ n a, L.B.height a ∉ s n → (v n).val a = 0) →
    (∀ a, h.h a = ∑' n, (v n).val a) →
    ∀ U : OpenSubgroup (FiniteAdelicGroupPoints F M),
    IsCompact (U : Set (FiniteAdelicGroupPoints F M)) →
    (∀ i, ∀ k ∈ finiteLevel U, ∀ a, (v i).val (k * a) = (v i).val a) →
    let w : ℕ → CompactTest F M := fun i => ⟨(v i).val, (v i).property.1⟩
    (∀ n (X : Fin n → smoothModel F L.induction.d) (m : ℕ),
      ∀ a ≤ Module.finrank ℝ L.A + 1, Summable fun i =>
        ∫ g, L.B.heightDerivative (((ellipticTest L.induction.hsmooth X)^[m]) (w i)).val a g
          ∂Measure.haar) →
    let r := entries L.B L.B.norm_action L.B.orbit L.B.U w
    Absolute h K V ∧ (∀ j : Labels D K V, Continuous (height h j) ∧ Integrable (height h j)) ∧
    AbsoluteTraces r ∧
    ∀ j₀ : Labels D K V,
      let T := L.family.terms L.inputs (L.label K V j₀.1 j₀.2) K.L V
      let t := fun i : L.family.Pair => entries L.B (T.norm_ρP i.1)
        (T.aestronglyMeasurable i.1) (T.twistOp i) w
      (∀ i, AbsoluteTraces (t i)) ∧
      ∀ᵐ p : L.A, Summable (fun e => r e p) ∧ (∀ i, Summable fun e => t i e p) ∧
        ∀ j : Labels D K V, let l := L.label K V j.1 j.2
          frequency h j p =
            (∑' e : ↥(l.parts K.L V L.B.action L.B.norm_action), r e.val p) +
            ∑ i : L.family.Pair, ((L.family.levi i.1).coefficient i.2.val : ℂ) *
              ∑' e : ↥(l.parts K.L V (T.ρP i.1) (T.norm_ρP i.1)), t i e.val p

end Langlands.Stabilization.Local.LeviConvergence
