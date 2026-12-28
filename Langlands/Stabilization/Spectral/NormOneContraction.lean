import Langlands.Stabilization.Spectral.WeightedFrame
import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame
import Langlands.Geometry.Manifold.SmoothGroupConjugation

/-! # Norm-one projection in a frame contraction -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete Langlands.Geometry.Manifold

namespace Langlands.Stabilization.Spectral

/-- The norm-one tangent projection is equivariant and self-adjoint for the
real trace pairing. In an inverse frame whose negative directions are
norm-one, projecting the second argument suffices for an unsigned contraction. -/
def NormOneContractionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
    (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    let Z := normOneTangent hs hG
    let B := weightedTangentPairing hs ρ
    let Ad := groupTangentConjugation 𝓘(ℝ, smoothModel F d)
      (G := InfiniteAdelicGroupPoints F G)
    (∀ Y : smoothModel F d, NormOneDirection hs Y → Z Y = Y) ∧
    (∀ k Y, Z (Ad k Y) = Ad k (Z Y)) ∧
    (∀ Y W, B (Z Y) W = B Y (Z W)) ∧
    ∀ {n : ℕ} (X : Fin n → smoothModel F d) (J : Finset (Fin n)),
      (∀ i ∈ J, NormOneDirection hs (X i)) →
      (∀ Y : smoothModel F d, (∑ i, ((if i ∈ J then -1 else 1) * B Y (X i)) • X i) = Y) →
      ∀ (D : smoothModel F d →ₗ[ℝ] ℝ) (E : smoothModel F d →ₗ[ℝ] ℂ),
        (∑ i, Complex.ofReal (D (Z (X i))) * E (Z (X i))) =
          ∑ i, Complex.ofReal (D (X i)) * E (Z (X i))

end Langlands.Stabilization.Spectral
