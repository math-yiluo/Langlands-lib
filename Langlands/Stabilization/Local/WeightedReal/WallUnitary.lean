import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallNormalization

/-! # Normalized wall intertwiners in fixed Hilbert pictures -/

noncomputable section

open MeasureTheory Langlands.RealReductive
open Langlands.Endoscopy.GenericIntertwining.SmoothModel
open Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
open Langlands.Archimedean (kFiniteVectors linearRepresentation)

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v b

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A normalized opposite pair yields a single unitary family indexed by the
imaginary wall coordinate, even at exceptional parameters. Holomorphic
continuation on each compact-finite vector uses the forward family. -/
def WallUnitaryStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} {P Q : ParabolicPair R} (w : WeylLift P Q)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (H : P.splitPart),
    σ.IsIrreducible → ∀ (hu : σ.IsUnitary) (hH : H ≠ 0)
    [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
    (J : w.Continuation σ μ) (J' : w.inverseLift.Continuation (w.act σ) η)
    (D : WallSpectrum) (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H))
    (U : ∀ ν, w.Operator σ ν) (V : ∀ t, w.inverseLift.Operator (w.act σ) t)
    (pair : Wall.NormalizedPair J J' D hu hf hb U V) (x : P.ComplexDual),
    let y := w.parameter x
    let τ := w.act σ
    let π := P.normalizedInductionRep σ x
    let π' := Q.normalizedInductionRep τ y
    let K := R.maximalCompact
    let d := P.wallDirection H
    ∃ N : ℝ → P.normalizedInductionSpace σ x ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ y,
      (∀ s (k : K) a, N s (π k a) = π' k (N s a)) ∧
      (∀ ν : P.ComplexDual, (ν H).re = 0 →
        (∀ F, N (ν H).im (P.normalizedInductionEmbed σ x F) =
          Q.normalizedInductionEmbed τ y (inPicture x y (U ν) F)) ∧
        ∀ F, (N (ν H).im).symm (Q.normalizedInductionEmbed τ y F) =
          P.normalizedInductionEmbed σ x (inPicture y x (w.returning (V (w.parameter ν))) F)) ∧
      ∀ a ∈ kFiniteVectors (linearRepresentation π) K,
        AnalyticOnNhd ℝ (fun s => N s a) Set.univ ∧
        ∃ f : ℂ → Q.normalizedInductionSpace τ y,
          AnalyticOnNhd ℂ f {z | z • d ∈ (pair.forwardFamily hH x).regular} ∧
          (∀ s : ℝ, f (s * Complex.I) = N s a) ∧
          ∃ F ∈ kFiniteVectors (Ind P σ x) K, P.normalizedInductionEmbed σ x F = a ∧
            ∀ z, f z = Q.normalizedInductionEmbed τ y (inPicture x y (U (z • d)) F)

end Langlands.Stabilization.Local.WeightedReal
