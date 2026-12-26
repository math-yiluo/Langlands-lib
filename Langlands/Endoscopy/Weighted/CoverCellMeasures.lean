import Langlands.Endoscopy.Weighted.CoverMotionMeasures
import Langlands.Endoscopy.Weighted.CoverCellMotion
import Langlands.Endoscopy.Weighted.LocalFaceStandard

/-! # Passing the covering stabilizer measures to each face -/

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

attribute [local instance] affine_cell affine_cell_source finiteType_cell

private theorem map_square {A B G H : Type*} [Group A] [Group B] [Group G] [Group H]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G] [MeasurableSpace H]
    [BorelSpace A] [BorelSpace B] [BorelSpace G] [BorelSpace H]
    (i : A ≃ₜ* G) (j : B ≃ₜ* H) (e : A ≃ₜ* B) (f : G ≃ₜ* H)
    {mA : Measure A} {mB : Measure B} {mG : Measure G} {mH : Measure H}
    (hi : mA.map i = mG) (hj : mB.map j = mH) (hf : mG.map f = mH)
    (h : ∀ x, j (e x) = f (i x)) : mA.map e = mB := by
  have mi : Measurable i := i.continuous.measurable
  have mj : Measurable j := j.continuous.measurable
  have me : Measurable e := e.continuous.measurable
  have mf : Measurable f := f.continuous.measurable
  have he : MeasurableEmbedding j := j.toHomeomorph.measurableEmbedding
  apply he.map_injective
  rw [Measure.map_map mj me, show j ∘ e = f ∘ i from funext h,
    ← Measure.map_map mf mi, hi, hj, hf]

namespace RationalLie.CellRow.Comparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    {B : CellRow.{0,v,w,k} M χ} {c : B.C} {m : B.row.Measures}

/-- Match the stabilizers at equal ambient vectors, with the prescribed
measure on the second one. -/
theorem exists_map {z : Space G} (h : B.image c = z)
    (t : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z))
    (P : B.Comparison c m (measureAt h t.ν)) :
    ∃ i : B.S c ≃ₜ* stabilizer (rationalPoints G) z,
      (∀ x, (i x).val = rationalPoints.map (M.cellLeviHom χ) x.val) ∧ (m.dt c).map i = t.dh := by
  subst z
  exact ⟨P.stabilizerIso, fun _ => rfl, P.map_stabilizer t⟩

end RationalLie.CellRow.Comparison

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

namespace CellRestriction
variable {E t} (B₁ : E.CellRestriction t) {W : Z.Heights}
  {m : ∀ c, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image c))}
  (N : W.Measures X₀ m) {c c' : X₀.I} (a : rationalPoints Cv.leviSc)
  (ha : rationalPoints.map Cv.iR a • E.motion.φ (X₀.image c) = X₀.image c')

omit [CharZero F] in
/-- The stabilizer measure used by the actual face row is preserved by
its corrected change of variables. -/
theorem map_face (hm : MotionInvariant Z m) :
    ((N.row t).dt c).map (B₁.change W a ha).onStabilizer = (N.row t).dt c' := by
  obtain ⟨i, hi, hmi⟩ := (N.comparison t c).exists_map (W.image X₀ t c) (m c)
  obtain ⟨j, hj, hmj⟩ := (N.comparison t c').exists_map (W.image X₀ t c') (m c')
  apply map_square i j (B₁.change W a ha).onStabilizer _ hmi hmj (hm E c c' a ha)
  intro x
  apply Subtype.ext
  rw [hj]
  change rationalPoints.map (D.S.cellLeviHom (Z.cell t).χ)
    (rationalPoints.map (Z.cell t).rS a * rationalPoints.map B₁.e.hom x.val *
      (rationalPoints.map (Z.cell t).rS a)⁻¹) =
    rationalPoints.map Cv.iR a * E.motion.β (i x).val * (rationalPoints.map Cv.iR a)⁻¹
  rw [map_mul, map_mul, map_inv, (Z.cell t).rS_points, B₁.group, hi]

/-- The resulting transport of a weighted Lie term with the covering
normalization, including its quotient measure. -/
def ofMotionInvariant (hm : MotionInvariant Z m) :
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
  exact (B₁.change W a ha).transport (N.row t) (B₁.map_face N a ha hm)

end CellRestriction
end WeightedMotion
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
