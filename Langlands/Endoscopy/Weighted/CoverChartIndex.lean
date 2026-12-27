import Langlands.Endoscopy.Weighted.CoverUnitIndex
import Langlands.Endoscopy.Weighted.CoverFaceStandard
import Langlands.Endoscopy.Weighted.CoverMotionMeasures

/-! # Stabilizer indices at the refined classes of a single twist -/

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
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassChart
variable {y : Fin n} {x : J y} (R : ClassChart B₀ y x)

/-- Take the two largest compact subgroups from regularity before
choosing the product-normalized quotient measure on the cover. -/
def units (c : (B₀.R y).orbit x) : StabilizerUnits (stabilizer (rationalPoints P.D) R.Y)
    (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c))) := by
  apply Classical.choice
  have hr : RegularTorus (X₀.image (label B₀ y x c)) :=
    ⟨X₀.regular _, (X₀.toral _).2⟩
  obtain ⟨_, U₁, hU, hu, _⟩ := R.regular.exists_orbit C.model Cv.isCover.isConnectedReductive
  obtain ⟨_, V₁, hV, hv, _⟩ := hr.exists_orbit Cv.model Cv.group
  exact ⟨⟨U₁, V₁, hU, hV, hu, hv⟩⟩

def originalUnit (C : CentralizerModel P) : OpenSubgroup (rationalPoints P.D) :=
  ⟨C.model.integralPoints, C.model.isOpen_integralPoints_localField⟩

def upperUnit (D : Cv.TorusModel) : OpenSubgroup (rationalPoints Cv.cover) :=
  ⟨D.S.integralPoints, D.S.isOpen_integralPoints_localField⟩

/-- The index attached to the original stabilizer at the transporter. -/
def originalIndex (c : (B₀.R y).orbit x) := (R.units c).original (originalUnit C) (R.atRep c).a

/-- The covering index with the number of distinct covering unit orbits. -/
def refinedIndex (D : Cv.TorusModel) (c : (B₀.R y).orbit x) :=
  Nat.card (unitPieces (rationalPoints.map (Cv.πD ≫ Cv.d)) (stabilizer (rationalPoints P.D) R.Y)
    (R.atRep c).a (originalUnit C) (upperUnit D)) * (R.units c).covering (upperUnit D)

variable {R} {R₀ : ∀ x, ClassChart B₀ y x}

omit [CharZero F] in
theorem NormalizedAt.compact_iff (h : NormalizedAt R₀ m) (A : CentralizerArrangement.{0,v,w,w'} L)
    (hu : CompactUnit (R₀ x).orbit.dh) (c : (B₀.R y).orbit x) :
    CompactUnit (m (label B₀ y x c)).dh ↔ (R₀ x).originalIndex c = (R₀ x).refinedIndex D c := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F P.D
  let := rationalPoint_locallyCompactSpace F P.D
  let := rationalPoint_secondCountableTopology F P.D
  let := rationalPoint_t2Space F Cv.cover
  let := rationalPoint_locallyCompactSpace F Cv.cover
  let := rationalPoint_secondCountableTopology F Cv.cover
  have : (groupHaar C.model).IsHaarMeasure := by unfold groupHaar; infer_instance
  have : (rationalPoints.map (Cv.πD ≫ Cv.d)).range.Normal := (coverGroup A Cv).1
  have he (g : rationalPoints Cv.cover) : g ∈ upperUnit D ↔
      rationalPoints.map (Cv.πD ≫ Cv.d) g ∈ originalUnit C := by
    change g ∈ D.S.integralPoints ↔ _
    rw [D.level, ← Cv.level]
    rfl
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  have hs := chart_stabilizer B₀ y x (R₀ x).r (R₀ x).Y hp (R₀ x).lifts c
  exact ((R₀ x).units c).compact_iff (R₀ x).orbit (m (label B₀ y x c)) he hs
    C.model.isCompact_integralPoints_localField D.S.isCompact_integralPoints_localField
    (continuous_rationalPointMap F (Cv.πD ≫ Cv.d).hom.hom) (groupHaar_self C.model)
    (groupHaar_self D.S) hu (h x c)

omit [CharZero F] in
/-- Every face uses exactly the same arithmetic tests, one for each
refined label of the specified twist. -/
theorem NormalizedAt.standard_iff (h : NormalizedAt R₀ m) (hu : ∀ x, CompactUnit (R₀ x).orbit.dh)
    (N : W.Measures X₀ m) (t : A.faceIndices) :
    (N.row t).Standard ↔ ∀ x c, (R₀ x).originalIndex c = (R₀ x).refinedIndex D c := by
  rw [N.standard_iff]
  constructor
  · exact fun h' x c => (h.compact_iff A (hu x) c).mp (h' _)
  · intro h' i
    obtain ⟨⟨x,c⟩, rfl⟩ := (B₀.index y).surjective i
    exact (h.compact_iff A (hu x) c).mpr (h' x c)

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
