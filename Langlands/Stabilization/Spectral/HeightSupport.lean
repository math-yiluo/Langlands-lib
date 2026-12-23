import Langlands.Stabilization.Spectral.ProperRemainder
import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift
import Langlands.Global.AdelicNormOneTangentFlow

/-! # Infinitesimal characters on the fixed split centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Spectral

universe u w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of the lift detects every fixed height direction and
its generators are central. The selected spectra are supported on characters
that vanish on all these generators. -/
def HeightSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (s : Label F G D.hsmooth)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)),
    let P := R.terms h s L V
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.hsmooth
    letI := smoothLieGroup F G D.hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let I := 𝓘(ℝ, smoothModel F D.d)
    let tangent : A → GroupLieAlgebra I (InfiniteAdelicGroupPoints F G) :=
      fun x => mfderiv 𝓘(ℝ, A) I B.infiniteLift 0 x
    Function.Injective tangent ∧
    (∀ x χ, infiniteCharacterLogDifferential F G D.hsmooth χ (tangent x) = B.embed x χ) ∧
    ∃ z : A → Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra I (InfiniteAdelicGroupPoints F G))),
      (∀ x, (z x).val = UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] tangent x)) ∧
      (∀ j : Label F G D.hsmooth, ¬ (∀ x, j.ν (z x) = 0) →
        j.parts L V B.action B.norm_action = ∅ ∧
        (∀ l, (selected j L V B P).selected l = ∅) ∧
        ∀ {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar) X,
          coefficient j L V B P hf X = 0) ∧
      ∀ {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar)
        (labels : Set (Label F G D.hsmooth))
        (radius : CanonicalInfinitesimalCharacter F G D.hsmooth → ℝ) (t : ℝ),
        atRadius L V B P hf labels radius t =
          atRadius L V B P hf {j ∈ labels | ∀ x, j.ν (z x) = 0} radius t

end Langlands.Stabilization.Spectral
