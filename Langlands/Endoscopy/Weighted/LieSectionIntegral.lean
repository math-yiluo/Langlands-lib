import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Ngo.LieOrbital
import Langlands.Ngo.LieSectionCoordinates

/-! # Stable Lie integrals in tangent and section coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration Langlands.Ngo
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open StableOrbit TwistedConjugacy ActionOrbital GeometricLie RationalLie

universe u

attribute [local instance] RelativeVector.affine

/-- The stable integral of the unit test on the Lie scheme is the sum of ordinary
orbital integrals of the rational Lie lattice. The measures on all the rational
stabilizers must come from the same torus measure, with arbitrary topological
group coordinates. The section-coordinate lemma is an explicit premise. -/
def LieSectionIntegralStatement : Prop :=
  LieSectionCoordinatesStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G) (V : RelativeVector M.group) (W : RelativeVector G)
    (L : Type u) [Field L] [Algebra F L] [IsGalois F L] [TopologicalSpace L]
    [IsTopologicalRing L] [T2Space L] (h : IsInducing (algebraMap F L))
    (x : Space G) {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] (_ : IsTorus J.toGrp)
    (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of F))) ≅
      fibreGroup W.adjointAction (lieSectionEquiv W x))
    (A : LieClassPoints (Points L G) (extend L G x))
    [Finite (RationalClasses (Points L G) (extend L G x))],
    letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
    letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
    letI : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
    letI := rationalPoint_isTopologicalGroup F J.toGrp
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : MeasurableSpace (rationalPoints G) := borel _
    letI : BorelSpace (rationalPoints G) := ⟨rfl⟩
    letI := rationalPoint_isTopologicalGroup F G
    letI : TopologicalSpace (Points L G) := G.affinePointsTopologicalSpace _
    letI : MeasurableSpace (fixedGroup (L ≃ₐ[F] L) (Points L G)) := borel _
    letI := lieGroupHaar_right M L h hG
    letI := galoisOnSections L W.X
    letI := actionOnSections L W.adjointAction
    let y := fixedSection L (lieSectionEquiv W x)
    Finite (RationalClasses (Points L G) y) ∧
    ∀ [Finite (RationalClasses (Points L G) y)] (dt : Measure (rationalPoints J.toGrp))
      [dt.IsHaarMeasure],
      let p := fun c => endpoint L G x (A.repr c)
      let H := fun c => stabilizer (rationalPoints G) (p c)
      letI : ∀ c, MeasurableSpace (LeftQuotient (H c)) := fun _ => borel _
      letI : ∀ c, BorelSpace (LeftQuotient (H c)) := fun _ => ⟨rfl⟩
      ∀ (ν : ∀ c, Measure (LeftQuotient (H c))),
        (∀ c, ∃ e : rationalPoints J.toGrp ≃ₜ* H c,
          letI := isMulRightInvariant_map e dt
          IsCompatible (H c) (groupHaar M) (dt.map e) (ν c)) →
        letI := Fintype.ofFinite (RationalClasses (Points L G) (extend L G x))
        (∑ c, orbitalIntegral (rationalPoints G) (p c) (ν c) (unitTest (lattice M))) =
          stableLieIntegral M V W L h (lieSectionEquiv W x) j dt

end Langlands.Endoscopy.Weighted
