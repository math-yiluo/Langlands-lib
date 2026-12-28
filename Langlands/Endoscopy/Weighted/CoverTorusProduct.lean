import Langlands.Endoscopy.Weighted.CoverClassMass
import Langlands.Endoscopy.Weighted.CoverCompactProduct
import Langlands.Endoscopy.Weighted.CoverReductionProof

/-! # The product on a regular class and its compact mass -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital CharZeroLocalField
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
  centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassChart

variable {y : Fin n} {x : J y} (R : ClassChart B₀ y x) {D : Cv.TorusModel}
  (E : CoverReduction (Cv.πD ≫ Cv.d) C.model D.S)

theorem compactImage_compact : IsCompact (R.compactImage : Set (rationalPoints P.D)) :=
  R.compactTorus.property.1.image continuous_subtype_val

/-- The integral centre lies in the largest compact subgroup of the stabilizer. -/
theorem center_le_compactImage :
    E.O.integralPoints.map (rationalPoints.map E.z) ≤ R.compactImage := by
  let Z := E.O.integralPoints.map (rationalPoints.map E.z)
  let S := stabilizer (rationalPoints P.D) R.Y
  have hc : IsCompact (Z : Set (rationalPoints P.D)) :=
    E.O.isCompact_integralPoints_localField.image (continuous_rationalPointMap F E.z.hom.hom)
  have hs : Z ≤ S := by
    rintro _ ⟨b, _, rfl⟩
    simpa only [one_mul, inv_one, mul_one] using E.center R.Y 1 b
  have hl := R.compactTorus.property.2 (Z.subgroupOf S)
    (R.orbit.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
  exact (Subgroup.map_subgroupOf_eq_of_le hs).symm.le.trans (Subgroup.map_mono hl)

/-- The map on the compact factors attached to the original class. -/
def torusProduct :
    E.O.integralPoints.prod (R.compactImage.comap (rationalPoints.map (Cv.πD ≫ Cv.d))) →*
      R.compactImage :=
  E.compactProduct (R.center_le_compactImage E)

theorem torusProduct_compact :
    IsCompact ((E.O.integralPoints.prod
      (R.compactImage.comap (rationalPoints.map (Cv.πD ≫ Cv.d)))) :
        Set (rationalPoints E.Z × rationalPoints Cv.cover)) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F P.D
  have he (g : rationalPoints Cv.cover) : g ∈ upperUnit D ↔
      rationalPoints.map (Cv.πD ≫ Cv.d) g ∈ originalUnit C := by
    change g ∈ D.S.integralPoints ↔ _
    rw [D.level, ← Cv.level]
    rfl
  exact E.O.isCompact_integralPoints_localField.prod
    (compact_preimage_of_level (continuous_rationalPointMap F (Cv.πD ≫ Cv.d).hom.hom)
      he D.S.isCompact_integralPoints_localField R.compactImage_compact)

theorem torusProduct_mass (A : CentralizerArrangement.{0,v,w,w'} L) :
    Finite (R.torusProduct E).ker ∧ (R.torusProduct E).range.index ≠ 0 ∧
      R.classMass A = kernelIndexRatio (R.torusProduct E) := by
  let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
  let : j₀.range.Normal := (coverGroup A Cv).1
  exact E.compactProduct_mass (R.center_le_compactImage E) D.reductive
    (D.level.trans Cv.level.symm) (QuotientGroup.mk' j₀.range) (QuotientGroup.ker_mk' _)
    R.compactImage_compact

/-- Positivity before choosing any compatible family of measures on the cover. -/
theorem classMass_pos (A : CentralizerArrangement.{0,v,w,w'} L) : 0 < R.classMass A := by
  obtain ⟨D⟩ := Cv.exists_torusModel
  obtain ⟨E⟩ := D.exists_reduction coverReduction_proof
  obtain ⟨hk, hi, he⟩ := R.torusProduct_mass E A
  rw [he]
  exact kernelIndexRatio_pos _ hk hi

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
