import Langlands.Endoscopy.Weighted.LieSectionIntegral
import Langlands.Endoscopy.Weighted.LieSectionQuotient
import Langlands.Endoscopy.Weighted.LieSectionHaar

/-! # Equality of stable Lie integrals in tangent and section coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration Langlands.Ngo
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open StableOrbit TwistedConjugacy ActionOrbital GeometricLie RationalLie LieSection

universe u
attribute [local instance] RelativeVector.affine

set_option maxHeartbeats 900000 in
/-- The model unit has the same stable orbital integral in both presentations. -/
theorem lieSectionIntegral : LieSectionIntegralStatement.{u} := by
  intro coord F _ _ _ _ G _ _ _ hG M V W L _ _ _ _ _ _ h x J _ _ hJ j A fin
  let : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
  let : MeasurableSpace (rationalPoints J.toGrp) := borel _
  let : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
  let := rationalPoint_isTopologicalGroup F J.toGrp
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : MeasurableSpace (rationalPoints G) := borel _
  let : BorelSpace (rationalPoints G) := ⟨rfl⟩
  let := rationalPoint_isTopologicalGroup F G
  let : TopologicalSpace (Points L G) := G.affinePointsTopologicalSpace _
  let : MeasurableSpace (fixedGroup (L ≃ₐ[F] L) (Points L G)) := borel _
  let := lieGroupHaar_right M L h hG
  let := galoisOnSections L W.X
  let := actionOnSections L W.adjointAction
  intro y
  obtain ⟨E, B, hB⟩ := classes (y := y) (chart W L) (chart_injective W L)
    (chart_galois W L) (chart_action W L) (chart_extend W L x) A
  refine ⟨Finite.of_surjective E E.surjective, ?_⟩
  intro _ dt _ p H
  let : ∀ c, MeasurableSpace (LeftQuotient (H c)) := fun _ => borel _
  let : ∀ c, BorelSpace (LeftQuotient (H c)) := fun _ => ⟨rfl⟩
  intro ν hν
  let : SMulDistribClass (L ≃ₐ[F] L) (Points L G) (cover F L ⟶ W.X) :=
    galoisOnSections_distrib L W.adjointAction
  let : IsTopologicalGroup (Points L G) := affinePointsIsTopologicalGroup G (CommAlgCat.of F L)
  let : BorelSpace (fixedGroup (L ≃ₐ[F] L) (Points L G)) := ⟨rfl⟩
  let e : rationalPoints G ≃ₜ* fixedGroup (L ≃ₐ[F] L) (Points L G) :=
    GaloisPoint.rationalFixedHomeomorph F L G h
  let f : Space G → (cover F L ⟶ W.X) := fun z => chart W L (extend L G z).val
  have hf : Function.Injective f := fun _ _ he =>
    Lie.lieKernelMapLinear_base_injective F L G (chart_injective W L he)
  have he (r : rationalPoints G) (z : Space G) : f (r • z) = e r • f z := by
    unfold f
    rw [extend_smul, chart_action]
    rfl
  have hp (c) : f (p c) = (B.repr (E c)).val • y.val := by
    change chart W L (extend L G (endpoint L G x (A.repr c))).val = _
    rw [extend_endpoint, chart_action, chart_extend, hB]
  let i := fixedStabilizerHomeomorph L W.adjointAction (lieSectionEquiv W x) h j
  obtain ⟨D, norm, hv⟩ := liftSum (G := Points L G) dt (automorphism hJ dt) (groupHaar M) f hf
    (unitTest (lattice M)) (unitTest (lieUnitSet M V W L)) (LieSection.unit M V W L coord)
    y (commute_isotropy L W.adjointAction _ j)
    (isClosed_coefficient_stabilizer L W.adjointAction y.val) i e he
    (lieGroupHaar M L h) (model M L h) p E B hp ν hν
  refine hv.trans (stableLieIntegral_eq M V W L h (lieSectionEquiv W x) j dt D ?_).symm
  have hi : sectionIsotropy L W.adjointAction (lieSectionEquiv W x) j =
      (toIsotropy (Points L G) y).comp i.toMonoidHom := by
    apply MonoidHom.ext
    intro t
    exact Subtype.ext (coefficientStabilizerEquiv_extend L W.adjointAction _ j h t)
  rw [hi]
  exact norm

end Langlands.Endoscopy.Weighted
