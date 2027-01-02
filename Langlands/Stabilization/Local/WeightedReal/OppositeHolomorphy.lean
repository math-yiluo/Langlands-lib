import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.InductionContinuousVectors

/-! # Scalar opposite intertwining integrals in the open positive chamber -/

noncomputable section

open MeasureTheory Langlands.RealReductive
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Fix the compact representative at parameter zero. In the open positive chamber
the scalar opposite integral converges absolutely and is holomorphic. A single
nonzero module intertwiner at each parameter realizes all these integrals. -/
def OppositeHolomorphyStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G), R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
      IsIrreducibleTemperedInducingRepresentation P σ →
      let N := P.coverNbar (MonoidHom.id G)
      letI : MeasurableSpace N := borel N
      ∀ μ : Measure N, μ.IsHaarMeasure →
      let D := P.positiveConeTranslate 0
      let K := R.maximalCompact
      let finite := fun (f : C(K, σ.Space)) (hf : P.IsCompactCovariant σ f) =>
        P.compactPictureVector 0 hf ∈ kFiniteVectors (linearRepresentation
          (P.normalizedInductionRep σ 0)) K
      let W := kFiniteVectors (linearRepresentation σ.action) P.zeroLevi.maximalCompact
      let B := fun (f : C(K, σ.Space)) (z : σ.Space) (g : G) (ν : P.ComplexDual) (n : N) =>
        ⟪z, P.compactExtension σ ν f (g * (n : G))⟫_ℂ
      IsOpen D ∧
      (∀ (f : C(K, σ.Space)) (hf : P.IsCompactCovariant σ f), finite f hf →
        ∀ z ∈ W, ∀ g, (∀ ν ∈ D, Integrable (B f z g ν) μ) ∧
          AnalyticOnNhd ℂ (fun ν => ∫ n, B f z g ν n ∂μ) D) ∧
      ∀ ν ∈ D,
        let P' := P.opposite
        let V := (P.normalizedInduction σ ν).toFrechet
        let V' := (P'.normalizedInduction σ ν).toFrechet
        let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
          (isHarishChandraModuleOf_harishChandra R V)
        let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V')
          (isHarishChandraModuleOf_harishChandra R V')
        ∃ j : X.Space →ₗ[ℂ] X'.Space, X.IsIntertwiner X' j ∧ j ≠ 0 ∧
          ∀ (f : C(K, σ.Space)) (hf : P.IsCompactCovariant σ f), finite f hf →
            ∃ (x : X.Space) (F' : P'.normalizedInductionSmooth σ ν),
              x.val = P.compactPictureVector ν hf ∧
              P'.normalizedInductionEmbed σ ν F' = (j x).val ∧
              ∀ (g : G), ∀ z ∈ W, ⟪z, F'.val g⟫_ℂ = ∫ n, B f z g ν n ∂μ

end Langlands.Stabilization.Local.WeightedReal
