import Langlands.Stabilization.Local.CompactSpectrum
import Langlands.Stabilization.Local.LeviPeak

/-! # Joint summability for a sequence of compact Levi tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.EllipticSeries

open Spectral LeviPeak

/-- A common finite level and summable frequency masses after archimedean
kernel differentiation suffice for the joint compact estimate of X.7.3. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum L.induction.hsmooth
      (canonicalL2RightAction F M centralSplitTorusCharacter L.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum L.induction.hsmooth (L.family.source L.inputs l).ρ)
    (K : AdelicLevels F M) (V : Finset (FinitePlace F))
    (v : ℕ → D.Test) (U : OpenSubgroup (FiniteAdelicGroupPoints F M))
    (S : Slice L.B),
    IsCompact (U : Set (FiniteAdelicGroupPoints F M)) →
    (∀ i, ∀ k ∈ finiteLevel U, ∀ a, (v i).val (k * a) = (v i).val a) →
    (∀ n (X : Fin n → smoothModel F L.induction.d) (m : ℕ),
      Summable fun i => ∫ p, S.frequencyMass
        (((ellipticTest L.induction.hsmooth X)^[m]) ⟨(v i).val, (v i).property.1⟩).val p) →
    Summable (fun b : Labels D K V × ℕ => ∫ p, ‖L.value K V b.1.1 b.1.2 (v b.2) p‖)

end Langlands.Stabilization.Local.EllipticSeries
