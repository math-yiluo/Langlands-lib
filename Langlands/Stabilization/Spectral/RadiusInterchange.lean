import Langlands.Stabilization.Spectral.FullSeparation
import Langlands.Stabilization.Spectral.HeightSupport
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Summing the virtual traces before Fourier integration -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct RealInnerProductSpace FourierTransform
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A frequency-independent summable majorant for the virtual traces and the
fixed-radius Fourier formula on the invariant pairs satisfying the height
condition. Only the untwisted spectra are used as input. -/
def RadiusInterchangeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (_ : CountedDiscreteSpectrum D.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter D.hG))
    (_ : ∀ l, CountedDiscreteSpectrum D.hsmooth (R.source h l).ρ)
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F)),
    let K := CanonicalSelectedTrace.outside (G := G) L.L V
    (∀ k, B.θ k ∈ K ↔ k ∈ K) → (∀ k ∈ K, B.ω k = 1) →
    ∀ (s : Label F G D.hsmooth) (C : ArchCartanFrame F G D.hsmooth) (f : CompactTest F G),
    let P := R.terms h s L.L V
    let label := heckeLabel D.hsmooth V (L.away V)
    let labels := label '' Set.univ
    let radius := infinitesimalRadius F G D.hsmooth C
    let T := fun (j : Label F G D.hsmooth) p =>
      Operators.trace j L.L V B P (piDisc j L.L V B P f.integrable p)
    (∃ w : labels → ℝ, Summable w ∧ ∀ j p, ‖T j.val p‖ ≤ w j) ∧
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.hsmooth
    letI := smoothLieGroup F G D.hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let I := 𝓘(ℝ, smoothModel F D.d)
    let tangent : A → GroupLieAlgebra I (InfiniteAdelicGroupPoints F G) :=
      fun x => mfderiv 𝓘(ℝ, A) I B.infiniteLift 0 x
    ∃ z : A → Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra I (InfiniteAdelicGroupPoints F G))),
      (∀ x, (z x).val = UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] tangent x)) ∧
      ∀ t : ℝ,
        let pairs := {a | IsInvariantLabel V B.θ B.ω (label a) ∧ (∀ x, a.1 (z x) = 0) ∧
          radius a.1 = t}
        let term := fun (i : pairs) p => T (label i.val) p
        let total := fun p => ∑' i, term i p
        (∀ p, Summable (fun i => ‖term i p‖)) ∧
        TendstoUniformly (fun a : Finset pairs => fun p => ∑ i ∈ a, term i p) total Filter.atTop ∧
        Integrable total ∧ (∫ p, total p) = atRadius L.L V B P f.integrable labels radius t ∧
        ∀ X : A,
          let value := fun i : pairs => coefficient (label i.val) L.L V B P f.integrable X
          Summable (fun i => ‖value i‖) ∧
          HasSum value (∫ p, (𝐞 ⟪X, p⟫ : ℂ) * total p)

end Langlands.Stabilization.Spectral
