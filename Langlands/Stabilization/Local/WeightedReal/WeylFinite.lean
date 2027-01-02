import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSameLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReindex

/-! # Weyl operators on compact-finite Hilbert vectors -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Analysis.Meromorphic
open Langlands.Endoscopy.GenericIntertwining.SmoothModel
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v b

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Transfer from smoothly induced sections to compact-finite Hilbert vectors
in fixed pictures. The image of each vector lies in a fixed finite-dimensional
space, is analytic on the regular domain and is weakly meromorphic. -/
def WeylFiniteStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} {P Q : ParabolicPair R} (w : WeylLift P Q)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup),
    ∀ (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (x : P.ComplexDual),
      let y := w.parameter x
      let τ := w.act σ
      let K := R.maximalCompact
      let π := P.normalizedInductionRep σ x
      let π' := Q.normalizedInductionRep τ y
      let H := kFiniteVectors (linearRepresentation π) K
      let H' := kFiniteVectors (linearRepresentation π') K
      let picture := fun (D : Set P.ComplexDual) (J : ∀ ν, w.Operator σ ν) =>
        ∃ U : P.ComplexDual → H →ₗ[ℂ] H',
          (∀ ν (k : K) (a b : H), b.val = π k a.val → (U ν b).val = π' k (U ν a).val) ∧
          ∀ a : H,
            (∃ F ∈ kFiniteVectors (Ind P σ x) K,
              P.normalizedInductionEmbed σ x F = a.val ∧
              ∀ ν, (U ν a).val = Q.normalizedInductionEmbed τ y (inPicture x y (J ν) F)) ∧
            FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun ν => (U ν a).val)) ∧
            AnalyticOnNhd ℂ (fun ν => (U ν a).val) D ∧
            ∀ L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ,
              IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => L (U ν a).val) D
      (∀ J : w.MeromorphicFamily σ x, picture J.regular J.op) ∧
      ∀ [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure w.domain)
        [IsFiniteMeasureOnCompacts μ] (hμ : w.MeasureLaw μ),
        let J := w.unnormalized hi hu hμ
        picture J.domain J.value ∧ ∃ c : ℝ, 0 ≤ c ∧ (P.positiveConeTranslate c).Nonempty ∧
          ∀ ν ∈ P.positiveConeTranslate c, ν ∈ J.domain ∧ w.Realizes μ (J.value ν)

end Langlands.Stabilization.Local.WeightedReal
