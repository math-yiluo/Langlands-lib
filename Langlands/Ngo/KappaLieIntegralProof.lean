import Langlands.Ngo.KappaLieIntegral

/-! # Independence of the normalized κ-orbital family -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo

open Nonstandard Nonstandard.ReductiveLieOrbit
open Endoscopy.ActionOrbital Endoscopy.StableOrbit Endoscopy.TwistedConjugacy

universe u

attribute [local instance] fieldL algebraL galoisL topL ringL t2L RelativeVector.affine

set_option maxHeartbeats 1500000 in
theorem kappaLieIntegral_comparison : KappaLieIntegralStatement.{u} := by
  intro k _ _ _ _ J _ _ d dt _
  have : IsAffine d.G.X.left := by
    have := d.reductive.isAffineHom
    exact isAffine_of_isAffineHom d.G.X.hom
  have : LocallyOfFiniteType d.G.X.hom := by
    have := d.reductive.smooth
    infer_instance
  let B := d.G.affinePoints (CommAlgCat.of k d.L)
  let Γ := d.L ≃ₐ[k] d.L
  let X := cover k d.L ⟶ d.lie.X
  let _ := galoisOnSections d.L d.lie.X
  let _ := actionOnSections d.L d.lie.adjointAction
  have hd : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
  let x := fixedSection d.L d.point
  have hf : Finite (RationalClasses B x) := d.finite
  let _ := d.G.affinePointsTopologicalSpace (CommAlgCat.of k d.L)
  let _ := d.G.affinePointsIsTopologicalGroup (CommAlgCat.of k d.L)
  let _ : MeasurableSpace (fixedGroup Γ B) := borel _
  let _ : BorelSpace (fixedGroup Γ B) := ⟨rfl⟩
  let _ : TopologicalSpace (rationalPoints d.G) := rationalPointTopology k d.G.X
  let _ := rationalPoint_locallyCompactSpace k d.G
  have : LocallyCompactSpace (fixedGroup Γ B) :=
    (GaloisPoint.rationalFixedHomeomorph k d.L d.G d.inducing).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let _ := rationalPointTopology k J.X
  let _ : MeasurableSpace (rationalPoints J.toGrp) := borel _
  let _ : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
  let _ := rationalPoint_isTopologicalGroup k J.toGrp
  have := lieGroupHaar_right d.model d.L d.inducing d.reductive
  have hn := sectionFamily_isNormalized d.L d.lie.adjointAction d.point d.centralizer
    d.inducing (lieGroupHaar d.model d.L d.inducing) dt
  let hl := GaloisPoint.conjugate_isLocallyConstant k d.L d.G
  let test := unitTest (lieUnitSet d.model d.integralLie d.lie d.L)
  have ht := fun A => orbitalTransport Γ B X x (rationalPoints J.toGrp)
    (sectionIsotropy d.L d.lie.adjointAction d.point d.centralizer)
    (fun _ _ => commute_isotropy d.L d.lie.adjointAction d.point d.centralizer _ _)
    (lieGroupHaar d.model d.L d.inducing) dt (d.family dt) A hn
  have h := @orbitalIndependence Γ B X _ _ _ _ _ _ hd x hf hl (d.family dt)
  constructor
  · exact (h _ (ht _ hn) (fun _ => 1) test).2.2
  intro A ha χ
  exact (h A (ht A ha) (lieOrbitWeight d χ) test).1

end Langlands.Ngo
