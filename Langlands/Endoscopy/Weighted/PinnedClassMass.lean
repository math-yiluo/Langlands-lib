import Langlands.Endoscopy.Weighted.PinnedBarredScale
import Langlands.Endoscopy.Weighted.ShiftedTorusMotion
import Langlands.Endoscopy.Weighted.CoverClassMass

/-! # The covering index ratio is constant within one twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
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

namespace ClassChart
set_option maxRecDepth 4096

omit [CharZero F] in
theorem classMass_congr {y : Fin n} {x x' : J y} (R : ClassChart B₀ y x) (R' : ClassChart B₀ y x')
    (A : CentralizerArrangement.{0,v,w,w'} L)
    (h : let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
         letI : j₀.range.Normal := (coverGroup A Cv).1
         let p := QuotientGroup.mk' j₀.range
         R.compactImage.map p = R'.compactImage.map p) :
    R.classMass A = R'.classMass A := by
  let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
  let : j₀.range.Normal := (coverGroup A Cv).1
  let p := QuotientGroup.mk' j₀.range
  exact congrArg (projectedMass ((originalUnit C).toSubgroup.map p)) h

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open scoped NNReal

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y) [Fintype J] (W : AmbientIntegrals T E)

/-- The index ratio computed solely in the original centralizer at one
unrefined representative. -/
def classRatio (x : J) : ℝ≥0 :=
  ((A.shifted.geometry W.ω 1).chart x).classMass (W.arrangement A.L)

/-- Use the rational class of the shifted base point as reference. -/
def twistRatio : ℝ≥0 :=
  A.classRatio W (A.row.reps.covers _ A.shift.base_mem).choose

private theorem small_eq (x : J) :
    ((A.shifted.geometry W.ω 1).chart x).r = (A.shifted.geometry W.ω 1).small := by
  exact MonoidHom.ext ((A.shifted.geometry W.ω 1).coordinates x).incl

private theorem small_embedding [IsAffine A.shift.n.group.X.left] :
    IsEmbedding (fun z : rationalPoints A.shift.n.group => (A.shifted.geometry W.ω 1).small z) := by
  let V := (W.arrangement A.L).V
  have h : (torusCentralizer (V.fM ≫ A.L.l ≫ A.L.p)).IsRepresentedBy (A.L.l ≫ A.L.p) := by
    rw [V.inLevi]
    exact V.centralizer
  let j := A.low.hom ≫ A.L.l ≫ A.L.p
  have hj : IsClosedSubgroup j :=
    IsClosedSubgroup.iso_comp A.low (V.split.isClosedSubgroup_torusCentralizer _ h)
  have : IsClosedImmersion j.hom.hom.left := hj
  have he : (fun z : rationalPoints A.shift.n.group => (A.shifted.geometry W.ω 1).small z) =
      ⇑(rationalPoints.map j) := by
    funext z
    exact rationalPoints_map_map A.low.hom (A.L.l ≫ A.L.p) z
  rw [he]
  exact (isClosedEmbedding_rationalPointMap F j.hom.hom).isEmbedding

namespace Transfer
variable {A} (R : A.Transfer)

include R in
set_option maxHeartbeats 5200000 in
/-- The two largest compact subgroups project to the same subgroup
of the quotient by the rational covering image. -/
theorem compact_image_eq (x x' : J) :
    let j := rationalPoints.map (A.Cv.πD ≫ A.Cv.d)
    letI : j.range.Normal := (coverGroup (W.arrangement A.L) A.Cv).1
    let p := QuotientGroup.mk' j.range
    let P := A.shifted.geometry W.ω 1
    (P.chart x).compactImage.map p = (P.chart x').compactImage.map p := by
  let : IsAffine A.shift.n.group.X.left := isAffine_of_isAffineHom A.shift.n.group.X.hom
  let Z := W.arrangement A.L
  let j := rationalPoints.map (A.Cv.πD ≫ A.Cv.d)
  let : j.range.Normal := (coverGroup Z A.Cv).1
  let p := QuotientGroup.mk' j.range
  let P := A.shifted.geometry W.ω 1
  let r : rationalPoints A.shift.n.group →* rationalPoints A.P.D := P.small
  let T₁ (i : J) := stabilizer (rationalPoints P.P.D) (P.chart i).Y
  have hm (i : J) : (T₁ i).comap r = stabilizer (rationalPoints A.shift.n.group) (A.row.x i) := by
    have h := (P.coordinates i).comap Z
    rw [A.small_eq W i] at h
    exact h
  have hl (i : J) : T₁ i ≤ r.range := by
    have h := (P.coordinates i).le Z
    rw [A.small_eq W i] at h
    exact h
  have hq : A.shift.π.range ≤ (p.comp r).ker := by
    have h := (P.coordinates x).image Z
    rw [A.small_eq W x] at h
    intro t ht
    change r t ∈ p.ker
    rw [show p.ker = j.range from QuotientGroup.ker_mk' _]
    exact h.le ht
  obtain ⟨f⟩ := A.shift.projected_equiv R.chart.target.orbit (p.comp r) hq
    (A.row.x x) (A.row.x x') (A.row.reps.mem x) (A.row.reps.mem x')
  let e := f.ambient (A.small_embedding W) (T₁ x) (T₁ x') (hm x) (hl x) (hm x') (hl x')
  let U₁ (i : J) := (P.chart i).compactTorus
  exact e.compact_eq (U₁ x).val (U₁ x').val (U₁ x).property.1 (U₁ x).property.2
    (U₁ x').property.1 (U₁ x').property.2

include R in
theorem classRatio_eq (x : J) : A.classRatio W x = A.twistRatio W := by
  let x' := (A.row.reps.covers _ A.shift.base_mem).choose
  let P := A.shifted.geometry W.ω 1
  exact ClassChart.classMass_congr (P.chart x) (P.chart x') (W.arrangement A.L)
    (R.compact_image_eq W x x')

/-- All refined labels give the same index ratio, including those lying
over different rational representatives in the shifted class. -/
theorem combined_mass (hn : Q.L.NeutralConjugacy) (c : A.shifted.Index) :
    ClassChart.unitMass (X₀ := (R.combined W hn).X₀) (B₀ := (R.combined W hn).B₀)
      (y := y) (R.combined W hn).D (R.combined W hn).R c = A.twistRatio W := by
  obtain ⟨x,t⟩ := c
  let P := A.shifted.geometry W.ω 1
  have h := ClassChart.unitMass_eq (B₀ := P.B₀) (y := y) (x := x) (R₀ := P.chart)
    (W.arrangement A.L) P.torus t
  exact h.trans (R.classRatio_eq W x)

end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
