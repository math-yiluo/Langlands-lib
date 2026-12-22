import Langlands.Ngo.KappaPicardMass
import Langlands.Ngo.Counting.TransporterClass
import Langlands.Ngo.Counting.CompletedTorusWeights

/-! # The inverse dual parameter on the Frobenius twists -/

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
open GroupTheory

universe u w t l

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

namespace Nonstandard.ReductiveLieOrbit.PicardData
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
variable {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  {d : ReductiveLieOrbit J}
  {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp} (P : PicardData.{u,w,t,l} d 𝓙)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "X" => (cover k d.L ⟶ d.lie.X)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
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

private local instance : IsSepClosure k d.L := ⟨d.closedL, inferInstance⟩
local notation "A" => affinePoints J.toGrp (CommAlgCat.of k d.L)
local notation "s" => picardAut 𝓙 P.Ω P.ρ P.hρ
local notation "Y" => torusAction k d.L J

/-- Compare the inertia-fixed group and torus with the extended points, using
one evaluation map for geometric Frobenius and one map on coinvariants. -/
def HasWeightCoordinates (c : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants) : Prop :=
  ∃ (I : Subgroup Γ) (Fr : Γ) (i : fixedGroup I B →* P.H)
    (j : fixedGroup I A →* rationalPoints (baseChanged k P.Ω J.toGrp))
    (e : TorusH1 k d.L J ≃* CommGroup.torsion (TwistCoinvariants s)),
  TrivialOnInertia I A ∧
  (∀ a : fixedGroup I B, ∃ b : fixedGroup I B, b.val = Fr • a.val ∧ i b = P.σ (i a)) ∧
  (∀ (a : fixedGroup I B) (p : fixedPoints Γ X), a.val • (x).val = p.val →
    i a • (P.f x).val = (P.f p).val) ∧
  (∀ (a : fixedGroup I A) (b : fixedGroup I B),
    b.val = (coefficientStabilizerEquiv d.L d.lie.adjointAction d.point d.centralizer a.val).val →
    i b = (P.c (j a)).val) ∧
  IsFrobeniusComparison I Fr j s (picardClass 𝓙 P.Ω) e ∧
  IsTwistCharacterComparison k d.L J s e c

/-- Pull back the inverse dual parameter along the map on twist classes. -/
def picardWeight (c : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants)
    (ξ : fixedDual Y) : PicardPoints 𝓙 P.Ω →* ℂˣ :=
  ((onCoinvariants Y ξ⁻¹).comp c.toMonoidHom).comp (GroupTheory.twistClass s)

/-- The explicit character is invariant. Its value agrees with the orbital
weight for the cup character, and every character admits such a lift. -/
def WeightComparison (c : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants) : Prop :=
  (∀ ξ a, P.picardWeight c ξ (s a) = P.picardWeight c ξ a) ∧
  (∀ (ξ : fixedDual Y) (χ : TorusH1 k d.L J →* ℂˣ),
    (∀ z v, χ z = v ↔ HasTorusValue k d.L J ξ z v) → P.MatchesWeight χ (P.picardWeight c ξ)) ∧
  ∀ χ : TorusH1 k d.L J →* ℂˣ, ∃ ξ : fixedDual Y, P.MatchesWeight χ (P.picardWeight c ξ)

end Nonstandard.ReductiveLieOrbit.PicardData

attribute [local instance] PicardData.fieldΩ PicardData.valuationΩ PicardData.algebraΩ
  PicardData.extensionΩ

/-- Character transport for every local Picard presentation with compatible
inertia and Frobenius coordinates. -/
def PicardWeightStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
    [IsAffine J.X.left] {d : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp}
    (P : PicardData.{u,w,t,l} d 𝓙),
    letI : IsSepClosure k d.L := ⟨d.closedL, inferInstance⟩
    ∀ c : TwistCoinvariants (picardAut 𝓙 P.Ω P.ρ P.hρ) ≃*
      Multiplicative (torusAction k d.L J).Coinvariants,
    P.HasWeightCoordinates c → P.WeightComparison c

end Langlands.Ngo
