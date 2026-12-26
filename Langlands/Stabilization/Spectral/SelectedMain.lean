import Langlands.Stabilization.Spectral.ProperSliceSeparation

/-! # Decay of the main compression at fixed spectral data -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

/-- The selected main operator has rapidly decreasing trace norm for every
restricted tensor. Its traces satisfy the joint estimate on any finite label set. -/
def SelectedMainStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (_ : Slice B)
    (_ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    {f : AdelicGroupPoints F G → ℂ} (_ : IsRestrictedTensor hsmooth L V f)
    (hf : Integrable f Measure.haar),
    (∀ (s : Label F G hsmooth) (r : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      IsTraceClass (mainOp s L V B hf p) ∧
      ∀ (I : Set (mainSpace s L V B)) (b : HilbertBasis I ℂ (mainSpace s L V B)),
        traceNormIn b (mainOp s L V B hf p) ≤ C * ((1 + ‖p‖) ^ r)⁻¹) ∧
    ∀ (labels : Set (Label F G hsmooth)) [Finite labels],
      TraceNormEstimate (fun j : labels => mainOp j.val L V B hf)

end Langlands.Stabilization.Spectral
