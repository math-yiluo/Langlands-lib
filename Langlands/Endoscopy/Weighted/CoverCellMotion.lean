import Langlands.Endoscopy.Weighted.FixedTorusHeight
import Langlands.Endoscopy.Weighted.CoverCellAction
import Langlands.Endoscopy.Weighted.LeviCoverWeightProof

/-! # Transporting the heights and measured terms of a covering cell -/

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
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeightedMotion
variable (E : WeightedMotion Z) (t : A.faceIndices)

/-- Restriction to the cell Levi, on points and on its Lie algebra. -/
structure CellRestriction where
  e : D.S.cellLevi (Z.cell t).χ ≅ D.S.cellLevi (Z.cell t).χ
  group : ∀ l, rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) (rationalPoints.map e.hom l) =
    E.motion.β (rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) l)
  lie : ∀ x, Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F (Lie.targetMapLieHom e.hom F x) =
    E.motion.φ (Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F x)

namespace CellRestriction
variable {E t} (B₁ : E.CellRestriction t) (W : Z.Heights)
open scoped Classical

omit [CharZero F] in
/-- Evaluate a chamber of the covering face by mapping it to the
ordinary face and adjoining the roots of the face to its chamber. -/
theorem face_height (l : rationalPoints (D.S.cellLevi (Z.cell t).χ))
    {p : Finset A.E}
    (hp : p ∈ parabolics (leviRoots A.R (A.chosenFace Z.ξ t)) (A.Rr.subtorusSpace A.V.f)) :
    (W.FL t).levi.height (rationalPoints.map (W.CS t).data.π (rationalPoints.map (Z.cell t).e.hom l)) p =
      Z.CH.centralizer.height (rationalPoints.map (Cv.πD ≫ Cv.d)
        (rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) l)) (A.chosenFace Z.ξ t ∪ p) := by
  have h := (W.FL t).height_face A.rootSet (A.chosenFace_mem Z.ξ t) hp
    (rationalPoints.map (Z.cover t).π (rationalPoints.map (Z.cell t).e.hom l))
    (W.FL t).N.one_mem (unitOfModel C.model).K.one_mem
  rw [mul_one, mul_one, (W.face t).1, ← (Z.cell t).levi_map] at h
  rw [(W.CS t).actual.1, h]

omit [CharZero F] in
/-- The ambient action preserves the covering height at every chamber,
by injectivity of the isometry from the covering apartment. -/
theorem height (l : rationalPoints (D.S.cellLevi (Z.cell t).χ)) :
    (W.CS t).data.sc.height (rationalPoints.map (Z.cell t).e.hom (rationalPoints.map B₁.e.hom l)) =
      (W.CS t).data.sc.height (rationalPoints.map (Z.cell t).e.hom l) := by
  funext p
  by_cases hp : p ∈ parabolics (W.CS t).Rs (W.CS t).as
  · obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hp
    have ha := isLeviSpace_leviRoots_of_mem_faces A.rootSet A.leviSpace (A.chosenFace_mem Z.ξ t)
    have hq := mem_parabolics_iff.mpr
      ⟨_, (W.CS t).data.comparison.isRegular_map ha hx, rfl⟩
    apply Subtype.ext
    apply (W.CS t).data.iso.injective
    rw [(W.CS t).data.height_map ha _ hx, (W.CS t).data.height_map ha _ hx,
      face_height W _ hq, face_height W _ hq, B₁.group, ← E.motion.group, E.eq_map]
    exact congrArg Subtype.val (E.iwasawa.height _
      ⟨_, union_mem_parabolics A.rootSet (A.chosenFace_mem Z.ξ t) hq⟩)
  · simp [TwistedHeightData.height, hp]

omit [CharZero F] in
theorem level (l : rationalPoints (D.S.cellLevi (Z.cell t).χ)) :
    rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) (rationalPoints.map B₁.e.hom l) ∈ D.S.integralPoints ↔
      rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) l ∈ D.S.integralPoints := by
  rw [D.level, ← Cv.level, Subgroup.mem_comap, Subgroup.mem_comap, B₁.group,
    ← E.motion.group, E.motion.level]

variable {c c' : X₀.I} (a : rationalPoints Cv.leviSc)
  (ha : rationalPoints.map Cv.iR a • E.motion.φ (X₀.image c) = X₀.image c')

omit [CharZero F] in
include ha in
theorem correction : rationalPoints.map (Z.cell t).rS a • Lie.targetMapLieHom B₁.e.hom F
    (((Z.cell t).points X₀).point c) = ((Z.cell t).points X₀).point c' := by
  have : Mono (D.S.cellLeviHom (Z.cell t).χ).hom.hom := (D.S.isRepresentedBy_cellLeviHom _).1
  apply Lie.targetMapLinear_injective (D.S.cellLeviHom (Z.cell t).χ) F
  change Lie.targetMapLieHom _ F _ = Lie.targetMapLieHom _ F _
  rw [← LeviDescentActual.smul_targetMapLieHom, (Z.cell t).rS_points, B₁.lie,
    (Z.cell t).points_image, (Z.cell t).points_image, ha]

open CoverLieMotion.CommonAdjoint

/-- Use the same rational correction in the common Levi on each cell. -/
def change : (W.rows X₀ t).row.ClassAutomorphism c c' where
  α := points B₁.e
  e := tangent B₁.e
  equivariant g x := (LeviDescentActual.smul_targetMapLieHom B₁.e.hom g x).symm
  level := rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ) ⁻¹' D.S.integralPoints
  measurable := (CentralizerArrangement.unitOn D.S (D.S.cellLeviHom (Z.cell t).χ)
    (D.S.cellLeviHom_closed _)).isOpen.measurableSet
  mass := ((Z.cell t).points X₀).mass
  preserves := Set.ext B₁.level
  lattice := by
    intro x
    change Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F (Lie.targetMapLieHom B₁.e.hom F x)
      ∈ RationalLie.lattice D.S ↔ Lie.targetMapLieHom (D.S.cellLeviHom (Z.cell t).χ) F x
      ∈ RationalLie.lattice D.S
    rw [B₁.lie, E.motion.lattice]
  r := rationalPoints.map (Z.cell t).rS a
  rational := ⟨RationalLie.conjugation _ _, fun _ => rfl⟩
  point := B₁.correction a ha
  vertices := by
    intro g
    change rationalPoints (D.S.cellLevi (Z.cell t).χ) at g
    refine ⟨0, fun p => ?_⟩
    rw [zero_add]
    let e := rationalPoints.map (Z.cell t).e.hom
    let r := rationalPoints.map (Z.cell t).rS a
    change (W.CS t).data.sc.centered (e (r * rationalPoints.map B₁.e.hom g)) p =
      (W.CS t).data.sc.centered (e g) p
    have hr : e r = (W.CS t).data.sc.embedM a := by
      rw [(W.CS t).actual.2.2.1]
      simp only [e, r, CentralizerCover.TorusModel.Cell.rS, rationalPoints.map_apply,
        Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Category.comp_id]
    rw [map_mul, hr, TwistedHeightData.centered_left]
    simp only [TwistedHeightData.centered, TwistedHeightData.vertex, e, B₁.height W g]

variable {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))} (N : W.Measures X₀ m)

/-- The standard normalization transports the stabilizer measure under
the corrected automorphism. -/
def ofStandard (hm : (N.row t).Standard) :
    (W.rows X₀ t).row.TermTransport (N.row t) c c' := by
  let χ := (Z.cell t).χ
  let L₀ := (W.rows X₀ t).row
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space L₀.G := rationalPoint_t2Space F (D.S.cellLevi χ)
  let : SecondCountableTopology L₀.G := rationalPoint_secondCountableTopology F (D.S.cellLevi χ)
  have hL := dynamicCentralizerReductive F Cv.cover Cv.group (D.S.genericCocharacter χ)
    (D.S.cellLevi χ) (D.S.cellLeviHom χ) (D.S.cellLeviHom_closed χ)
    (D.S.isRepresentedBy_cellLeviHom χ)
  let : L₀.dg.IsMulRightInvariant := haar_right hL ((Z.cell t).points X₀).dl
  exact (B₁.change W a ha).transport (N.row t) ((B₁.change W a ha).map_standard (N.row t) hm)

end CellRestriction
end WeightedMotion
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
