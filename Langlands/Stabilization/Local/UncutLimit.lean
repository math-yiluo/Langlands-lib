import Langlands.Stabilization.Local.CutOperator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Constructing twisted frequency operators from the compact cuts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform ContDiff
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.UncutLimit
open LeviPeak

universe v

/-- A common bound for the images of the compact twisted operators suffices
to integrate the uncut test weakly on the core, with uniqueness. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D) (h : Cut L)
    (π : AdelicOmegaRep.{0,v} D) (W : Submodule ℂ π.core) [FiniteDimensional ℂ W],
    (∀ X, ContDiff ℝ ∞ (h.b X)) →
    (∀ X p : L.A, ∃ f : D.Test,
      (∀ y, f.val y = (𝐞 (-⟪L.B.height y, p⟫) : ℂ) * (h.test X).val y) ∧
      (π.twistedOperator f).val.range ≤ W) →
    (∀ (x : π.core) (ℓ : π.V →L[ℂ] ℂ),
      Integrable (fun y => h.h y * ℓ (π.rho y (π.twist x.val))) Measure.haar) →
    ∃ T : L.A → finiteRankEnd π.core,
      CutOperator.Uncut h π T ∧ (∀ p, (T p).val.range ≤ W) ∧
      ∀ U, CutOperator.Uncut h π U → U = T

#check Statement

end Langlands.Stabilization.Local.UncutLimit
