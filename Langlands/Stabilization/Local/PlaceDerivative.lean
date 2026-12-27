import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift
import Langlands.TraceFormula.TwistedDiscrete.EllipticTest
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct

/-! # A finite-place factor in the derivative bounds for the Levi spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.PlaceDerivative

/-- Norm of the height derivative after iterating the elliptic test operator. -/
def mass {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G} {A : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hG A) {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    {n : ℕ} (X : Fin n → smoothModel F d) (m a : ℕ) (v : CompactTest F G) :
    AdelicGroupPoints F G → ℝ :=
  B.heightDerivative (((ellipticTest hs X)^[m]) v).val a

/-- Separate a finite-place factor in the height derivative after all the
archimedean test differentiations, with the same Haar normalization for every order. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G} {A : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hG A) {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (p : FinitePlace F)
    [MeasurableSpace (PlaceGroupPoints F G (.inr p))] [BorelSpace (PlaceGroupPoints F G (.inr p))]
    (μp : Measure (PlaceGroupPoints F G (.inr p))) [μp.IsHaarMeasure],
    ∃ ν₀ : Measure (awaySubgroup F G p), ν₀.IsHaarMeasure ∧
      Measure.map (placeSplitting F G p) (μp.prod ν₀) = Measure.haar ∧
      ∀ (n : ℕ) (X : Fin n → smoothModel F d) (m a : ℕ) (v : CompactTest F G),
      Integrable (fun z : awaySubgroup F G p => mass B hs X m a v z.val) ν₀ ∧
      ∀ (f : PlaceGroupPoints F G (.inr p) → ℂ) (w : CompactTest F G),
      (∀ y (z : awaySubgroup F G p), w.val (ofPlace F G (.inr p) y * z.val) = f y * v.val z.val) →
      (∀ y (z : awaySubgroup F G p),
        mass B hs X m a w (ofPlace F G (.inr p) y * z.val) = ‖f y‖ * mass B hs X m a v z.val) ∧
      (Integrable f μp → (∫ g, mass B hs X m a w g ∂Measure.haar) =
        (∫ y, ‖f y‖ ∂μp) * ∫ z : awaySubgroup F G p, mass B hs X m a v z.val ∂ν₀)

end Langlands.Stabilization.Local.PlaceDerivative
