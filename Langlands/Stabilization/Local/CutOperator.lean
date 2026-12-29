import Langlands.Stabilization.Local.LeviPeak
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Compact height cutoffs on weakly integrated twisted operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform ContDiff
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.CutOperator
open LeviPeak

universe v

/-- The uncut family of twisted operators in a fixed representation.
The finite-dimensional range bound is uniform in frequency. -/
def Uncut {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} {L : AdelicDiscreteModel D} (h : Cut L)
    (π : AdelicOmegaRep.{0,v} D) (T : L.A → finiteRankEnd π.core) : Prop :=
  (∃ W : Submodule ℂ π.core, FiniteDimensional ℂ W ∧ ∀ p, (T p).val.range ≤ W) ∧
  ∀ (x : π.core) (ℓ : π.V →L[ℂ] ℂ),
    let a := fun y => h.h y * ℓ (π.rho y (π.twist x.val))
    Integrable a Measure.haar ∧ ∀ p,
      ℓ ((T p).val x).val =
        ∫ y, (𝐞 (-⟪L.B.height y, p⟫) : ℂ) * a y ∂Measure.haar

/-- The compact character of the modulated test is obtained from the
uncut trace by convolution with the Fourier transform of the height cutoff. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D) (h : Cut L)
    (π : AdelicOmegaRep.{0,v} D) (T : L.A → finiteRankEnd π.core), Uncut h π T →
    ∀ X p : L.A, ContDiff ℝ ∞ (h.b X) → ∀ f : D.Test,
      (∀ y, f.val y = (𝐞 (-⟪L.B.height y, p⟫) : ℂ) * (h.test X).val y) →
      (∀ (x : π.core) (ℓ : π.V →L[ℂ] ℂ),
        ℓ ((π.twistedOperator f).val x).val =
          ∫ u, ℓ ((T u).val x).val * 𝓕 (h.b X) (p - u)) ∧
      Integrable (fun u => FiniteRankEnd.trace (T u) * 𝓕 (h.b X) (p - u)) ∧
      π.character f = ∫ u, FiniteRankEnd.trace (T u) * 𝓕 (h.b X) (p - u)

#check Uncut
#check Statement

end Langlands.Stabilization.Local.CutOperator
