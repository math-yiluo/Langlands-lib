import Langlands.Endoscopy.Weighted.CoverCellMotion
import Langlands.GroupScheme.RepresentedSubgroupTransport

/-! # Restricting a common adjoint action to the face preimage -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {H₀ : GroupScheme (Spec (CommRingCat.of F))} {J : LocalFieldIntegralModel F H₀}
  (E : CoverLieMotion.CommonAdjoint D.hom J) (z : J.integralSections)
  (he : (CommGroupScheme.groupHom A.V.f ≫ A.i₀) ≫ (E.originalIso z).hom =
    CommGroupScheme.groupHom A.V.f ≫ A.i₀) (Z : A.CoverCells D) (t : A.faceIndices)

include he in
omit [CharZero F] in
/-- Fixing the split torus in the centralizer preserves the full inverse
image of the face Levi on the cover. -/
theorem preserves_face :
    ((Dynamic.centralizer (CommGroupScheme.groupHom ((Z.levi t).ν ≫ A.V.f) ≫ A.i₀)).comap
      (Cv.πD ≫ Cv.d)).comap (E.coverIso z).hom =
    (Dynamic.centralizer (CommGroupScheme.groupHom ((Z.levi t).ν ≫ A.V.f) ≫ A.i₀)).comap
      (Cv.πD ≫ Cv.d) := by
  let u := CommGroupScheme.groupHom ((Z.levi t).ν ≫ A.V.f) ≫ A.i₀
  have h : u ≫ (E.originalIso z).hom = u := by
    change ((CommGroupScheme.groupHom (Z.levi t).ν ≫ CommGroupScheme.groupHom A.V.f) ≫ A.i₀) ≫
      (E.originalIso z).hom = (CommGroupScheme.groupHom (Z.levi t).ν ≫
      CommGroupScheme.groupHom A.V.f) ≫ A.i₀
    rw [Category.assoc (CommGroupScheme.groupHom (Z.levi t).ν),
      Category.assoc (CommGroupScheme.groupHom (Z.levi t).ν), he]
  have hc : (Dynamic.centralizer u).comap (E.originalIso z).hom = Dynamic.centralizer u := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer]
    exact (torusCentralizer_eq_comap_of_iso_square u u (Iso.refl _) (E.originalIso z)
      (by rw [h, Iso.refl_hom, Category.id_comp])).symm
  rw [← SubgroupFunctor.comap_comp, E.commutes, SubgroupFunctor.comap_comp, hc]

include he in
omit [CharZero F] in
theorem exists_cell_iso : ∃ e : D.S.cellLevi (Z.cell t).χ ≅ D.S.cellLevi (Z.cell t).χ,
    e.hom ≫ D.S.cellLeviHom (Z.cell t).χ = D.S.cellLeviHom (Z.cell t).χ ≫ (E.coverIso z).hom := by
  let hr := (Z.cover t).represents
  have h := preserves_face E z he Z t
  let f := hr.isoOfComap hr (E.coverIso z) h
  have hf : f.hom ≫ (Z.cover t).incl = (Z.cover t).incl ≫ (E.coverIso z).hom :=
    hr.isoOfComap_hom_comp hr (E.coverIso z) h
  refine ⟨(Z.cell t).e ≪≫ f ≪≫ (Z.cell t).e.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, ← (Z.cell t).incl, Category.assoc,
    Iso.inv_hom_id_assoc, hf]

/-- Transport through the given identification of the cell Levi with
its face preimage. The group and tangent maps use the same isomorphism. -/
def adjointRestriction : (weightedMotion E z Z he).CellRestriction t := by
  let e := (exists_cell_iso E z he Z t).choose
  have he' : e.hom ≫ D.S.cellLeviHom (Z.cell t).χ =
      D.S.cellLeviHom (Z.cell t).χ ≫ (E.coverIso z).hom := (exists_cell_iso E z he Z t).choose_spec
  refine ⟨e, ?_, ?_⟩
  · intro l
    change (l ≫ e.hom.hom.hom) ≫ (D.S.cellLeviHom (Z.cell t).χ).hom.hom =
      (l ≫ (D.S.cellLeviHom (Z.cell t).χ).hom.hom) ≫ (E.coverIso z).hom.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, he', Grp.comp_hom_hom]
  · intro x
    change Lie.targetMapLinear (D.S.cellLeviHom (Z.cell t).χ) F (Lie.targetMapLinear e.hom F x) =
      Lie.targetMapLinear (E.coverIso z).hom F (Lie.targetMapLinear (D.S.cellLeviHom (Z.cell t).χ) F x)
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, he', Lie.targetMapLinear_comp,
      LinearMap.comp_apply]

variable {Z} {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))} (N : W.Measures X₀ m)

/-- Transport the term at an arbitrary face after one correction on the
common covering Levi. -/
def adjointTransport (hm : (N.row t).Standard) {c c' : X₀.I} (a : rationalPoints Cv.leviSc)
    (ha : rationalPoints.map Cv.iR a • (E.motion z).φ (X₀.image c) = X₀.image c') :
    (W.rows X₀ t).row.TermTransport (N.row t) c c' :=
  (adjointRestriction E z he Z t).ofStandard W a ha N hm

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
