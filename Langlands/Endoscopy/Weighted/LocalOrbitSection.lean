import Langlands.Endoscopy.Nonstandard.FullLeviUnitSum
import Langlands.Endoscopy.Weighted.LieSectionIntegral
import Langlands.Galois.Local.SeparableInertiaDefinitions

/-! # The ordinary class sum as a stable integral of a Lie section -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open StableOrbit GeometricLie RationalLie LocalGalois LocalGalois.Separable

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RelativeVector.affine

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F

/-- Finiteness for the section corresponding to a tangent vector over the separable closure. -/
def LieSection.FiniteClasses (W : RelativeVector G) (x : Space G) : Prop :=
  letI := galoisOnSections K W.X
  letI := actionOnSections K W.adjointAction
  Finite (RationalClasses (Points K G) (fixedSection K (lieSectionEquiv W x)))

/-- Use the original integral model, the corresponding Lie section and the
spectral norm topology on the separable closure. -/
def LieSection.ofTangent (hG : IsConnectedReductive G) (B : IntegralModel ↥𝒪[F] F G)
    (U : RelativeVector B.group) (W : RelativeVector G) (x : Space G)
    (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of F))) ≅
      fibreGroup W.adjointAction (lieSectionEquiv W x)) (hf : LieSection.FiniteClasses W x) :
    ReductiveLieOrbit J where
  G := G
  reductive := hG
  model := B
  integralLie := U
  lie := W
  point := lieSectionEquiv W x
  centralizer := j
  L := K
  topL := sepClosureTopology F
  ringL := by let := sepClosureNormedField F; exact inferInstance
  t2L := by let := sepClosureNormedField F; exact inferInstance
  inducing := by
    let := localNormedField F
    let := localNormedField_ultrametric F
    let := localNormedField_complete F
    let := sepClosureNormedField F
    let := spectralNorm.normedAlgebra F K
    exact (algebraMap_isometry F K).isEmbedding.isInducing
  finite := hf

end

/-- The unit sum at the identity embedding agrees with the stable integral
of the associated section for every transported centralizer measure. -/
def LocalOrbitSectionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] (hG : IsConnectedReductive G)
    (B : IntegralModel ↥𝒪[F] F G) (U : RelativeVector B.group) (W : RelativeVector G)
    (x : Space G) (O : LocalOrbit (𝟙 G) x)
    {T J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] (_ : IsTorus J.toGrp) (φ : T ≅ J) (i : T.toGrp ⟶ G),
    (elementCentralizer G x.toMul).IsRepresentedBy i →
    ∃ (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of F))) ≅
      fibreGroup W.adjointAction (lieSectionEquiv W x)) (hf : LieSection.FiniteClasses W x),
      let s := LieSection.ofTangent hG B U W x j hf
      letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
      letI : MeasurableSpace (rationalPoints T.toGrp) := borel _
      letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
      letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
      ∀ (dt : pointMeasure T), dt.IsHaarMeasure →
        ∃ (dt' : pointMeasure J) (_ : dt'.IsHaarMeasure),
          dt' = dt.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)) ∧
          ∀ (D : LocalParabolics B (𝟙 G)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
            [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
            (pr : (rationalCharacters G →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
            (m : (O.data D pr dv).Measures) (f : (O.data D pr dv).TorusIdentifications T),
            LieSumData.InducedByTorus f dt m → (O.data D pr dv).unitOrbitalSum m = s.orbital dt'

end Langlands.Endoscopy.Weighted
