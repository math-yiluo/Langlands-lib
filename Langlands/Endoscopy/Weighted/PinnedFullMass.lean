import Langlands.Endoscopy.Weighted.PinnedFullTransfer
import Langlands.Endoscopy.Weighted.PinnedClassMass
import Langlands.Endoscopy.Weighted.CoverClassOrders

/-! # Stabilizer volumes for matching in the full derived cover -/

noncomputable section
open scoped NNReal
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

open private Unramified.PinnedLevi.ExponentialPosition.small_eq
  Unramified.PinnedLevi.ExponentialPosition.small_embedding from Langlands.Endoscopy.Weighted.PinnedClassMass

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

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

open Nonstandard GeometricLie StableOrbit LocalDuality

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)
variable [Fintype J] (W : AmbientIntegrals T E)

/-- A refined representative and the three tori computing its compact volume. -/
structure CoverTori where
  c : A.shifted.Index
  red : CoverReduction (A.Cv.πD ≫ A.Cv.d) A.C.model A.torus.S
  power : red.PowerData
  lower : StabilizerTorus (((A.shifted.geometry W.ω 1).chart c.1).Y)
  upper : StabilizerTorus (A.shifted.representatives.image c)

namespace CoverTori
variable {A W}

theorem exists_at (c : A.shifted.Index) : ∃ B : A.CoverTori W, B.c = c := by
  obtain ⟨R, ⟨hR⟩⟩ := A.torus.power_reduction
  let V₁ := A.shifted.representatives
  have hr : RegularTorus (V₁.image c) := ⟨V₁.regular c, (V₁.toral c).2⟩
  exact ⟨⟨c, R, hR, StabilizerTorus.ofRegular
    (((A.shifted.geometry W.ω 1).chart c.1).regular), StabilizerTorus.ofRegular hr⟩, rfl⟩

instance (A : ExponentialPosition I K S y) (W : AmbientIntegrals T E) : Nonempty (A.CoverTori W) := by
  obtain ⟨x, _⟩ := A.row.reps.covers _ A.shift.base_mem
  let c : A.shifted.Index := ⟨x, Quotient.mk _ ⟨A.row.x x, 1, one_smul _ _⟩⟩
  exact ⟨(exists_at (A := A) (W := W) c).choose⟩

variable (B₁ : A.CoverTori W)

def centerOrder : ℕ := LieSumData.compactOrder B₁.red.centerTorus B₁.red.torus

theorem centerOrder_pos : 0 < B₁.centerOrder := LieSumData.compactOrder_pos B₁.red.torus

end CoverTori

/-- Positivity only needs the centralizer arrangement at the base class. -/
theorem twistRatio_positive : 0 < A.twistRatio W :=
  ((A.shifted.geometry W.ω 1).chart (A.row.reps.covers _ A.shift.base_mem).choose).classMass_pos
    (W.arrangement A.L)

section Chart
variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (chart : A.shift.PinnedChart T₀)
include chart

set_option maxHeartbeats 5200000 in
/-- The pinning chart gives equality after projection to the quotient by the
rational covering image, independently of the reading of the transfer factor. -/
theorem compact_image_of_chart (x x' : J) :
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
    rw [Unramified.PinnedLevi.ExponentialPosition.small_eq A W i] at h
    exact h
  have hl (i : J) : T₁ i ≤ r.range := by
    have h := (P.coordinates i).le Z
    rw [Unramified.PinnedLevi.ExponentialPosition.small_eq A W i] at h
    exact h
  have hq : A.shift.π.range ≤ (p.comp r).ker := by
    have h := (P.coordinates x).image Z
    rw [Unramified.PinnedLevi.ExponentialPosition.small_eq A W x] at h
    intro t ht
    change r t ∈ p.ker
    rw [show p.ker = j.range from QuotientGroup.ker_mk' _]
    exact h.le ht
  obtain ⟨f⟩ := A.shift.projected_equiv chart.target.orbit (p.comp r) hq
    (A.row.x x) (A.row.x x') (A.row.reps.mem x) (A.row.reps.mem x')
  let e := f.ambient (Unramified.PinnedLevi.ExponentialPosition.small_embedding A W) (T₁ x) (T₁ x') (hm x) (hl x) (hm x') (hl x')
  let U₁ (i : J) := (P.chart i).compactTorus
  exact e.compact_eq (U₁ x).val (U₁ x').val (U₁ x).property.1 (U₁ x).property.2
    (U₁ x').property.1 (U₁ x').property.2

theorem classRatio_of_chart (x : J) : A.classRatio W x = A.twistRatio W := by
  let x' := (A.row.reps.covers _ A.shift.base_mem).choose
  let P := A.shifted.geometry W.ω 1
  exact ClassChart.classMass_congr (P.chart x) (P.chart x') (W.arrangement A.L)
    (A.compact_image_of_chart W chart x x')

end Chart

namespace FullTransfer
variable {A} (R : A.FullTransfer)

include R in
theorem classRatio_eq (x : J) : A.classRatio W x = A.twistRatio W :=
  A.classRatio_of_chart W R.chart x

include R in
theorem ratio_orders (B₁ : A.CoverTori W) :
    A.twistRatio W = (B₁.centerOrder : ℝ≥0) * B₁.upper.order / B₁.lower.order := by
  rw [← R.classRatio_eq W B₁.c.1]
  exact ((A.shifted.geometry W.ω 1).chart B₁.c.1).classMass_orders (W.arrangement A.L)
    B₁.power B₁.c.2 B₁.lower B₁.upper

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

end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
