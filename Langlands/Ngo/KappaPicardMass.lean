import Langlands.Ngo.KappaLieIntegral

/-! # Weighted local Picard mass for a reductive Lie orbit -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u w t l

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

namespace Nonstandard.ReductiveLieOrbit.PicardData
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
variable {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] {d : ReductiveLieOrbit J}
  {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp} (P : PicardData.{u,w,t,l} d 𝓙)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "X" => (cover k d.L ⟶ d.lie.X)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "F" => (fixedGroup Γ B)
local notation "x" => (fixedSection d.L d.point)

private local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
private local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
private local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
private local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
private local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ groupH actionY
  topQ groupTopQ measQ borelQ actionM skeleton

local notation "s" => picardAut 𝓙 P.Ω P.ρ P.hρ

/-- Equality of the Galois weight of a rational orbit and the Picard weight
of its Frobenius coboundary, before summing or choosing any measures. -/
def MatchesWeight (χ : TorusH1 k d.L J →* ℂˣ) (ω : PicardPoints 𝓙 P.Ω →* ℂˣ) : Prop :=
  ∀ (b : Transporter B x) (g : P.H),
    g • (P.f x).val = (P.f ⟨b.val • (x).val, b.property⟩).val →
    ∀ j : stabilizer P.H (P.f x).val, g⁻¹ * P.σ g = j.val →
    lieOrbitWeight d χ (invariant B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G) b) =
      (ω (picardProjection 𝓙 P.Ω P.c j) : ℂ)

/-- The mass of the twisted Picard quotient with a Frobenius-invariant character. -/
def weightedCount (ω : PicardPoints 𝓙 P.Ω →* ℂˣ) (hω : ∀ a, ω (s a) = ω a) : ℂ :=
  weightedCard P.finite (twistWeight s P.τ P.compatM ω hω)

end Nonstandard.ReductiveLieOrbit.PicardData

attribute [local instance] PicardData.fieldΩ PicardData.valuationΩ PicardData.algebraΩ
  PicardData.extensionΩ

/-- The local mass formula under the hypotheses of a Picard presentation
and the pointwise comparison of the two character evaluations. -/
def KappaPicardMassStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] {d : ReductiveLieOrbit J}
    {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp} (P : PicardData.{u,w,t,l} d 𝓙),
    letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
    letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
    ∀ (dt : pointMeasure J) [dt.IsHaarMeasure] (χ : TorusH1 k d.L J →* ℂˣ)
      (ω : PicardPoints 𝓙 P.Ω →* ℂˣ) (hω : ∀ a, ω (picardAut 𝓙 P.Ω P.ρ P.hρ a) = ω a),
    P.MatchesWeight χ ω → P.weightedCount ω hω =
      (dt.real (𝓙.integralPoints : Set (rationalPoints J.toGrp)) : ℂ) * kappaLieIntegral d dt χ

end Langlands.Ngo
