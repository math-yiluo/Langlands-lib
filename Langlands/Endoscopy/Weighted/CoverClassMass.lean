import Langlands.Endoscopy.Weighted.CoverChartScale
import Langlands.Endoscopy.Weighted.CoverIntrinsicMass

/-! # An index ratio before refining rational classes -/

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
open scoped NNReal ENNReal

variable {y : Fin n} {x : J y} {R₀ : ∀ x, ClassChart B₀ y x}

variable (R : ClassChart B₀ y x)

/-- The original stabilizer has a largest compact subgroup, chosen
before any transporter or covering integral model. -/
def compactTorus : {U : Subgroup (stabilizer (rationalPoints P.D) R.Y) //
    IsCompact (U : Set (stabilizer (rationalPoints P.D) R.Y)) ∧
    ∀ V : Subgroup (stabilizer (rationalPoints P.D) R.Y),
      IsCompact (V : Set (stabilizer (rationalPoints P.D) R.Y)) → V ≤ U} := by
  apply Classical.choice
  obtain ⟨_, U₁, hU, hu, _⟩ := R.regular.exists_orbit C.model Cv.isCover.isConnectedReductive
  exact ⟨⟨U₁, hU, hu⟩⟩

/-- The original compact subgroup, viewed in the ambient centralizer. -/
def compactImage : Subgroup (rationalPoints P.D) :=
  R.compactTorus.val.map (stabilizer (rationalPoints P.D) R.Y).subtype

/-- The index ratio of the two projected subgroups. It gives the transported
volume under the hypotheses of `NormalizedAt.class_mass`. -/
def classMass (A : CentralizerArrangement.{0,v,w,w'} L) : ℝ≥0 :=
  let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
  letI : j₀.range.Normal := (coverGroup A Cv).1
  let q := QuotientGroup.mk' j₀.range
  projectedMass ((originalUnit C).toSubgroup.map q) (R.compactImage.map q)

omit [CharZero F] in
theorem units_eq (c : (B₀.R y).orbit x) : (R.units c).U = R.compactTorus.val :=
  le_antisymm (R.compactTorus.property.2 _ (R.units c).compact)
    ((R.units c).largest _ R.compactTorus.property.1)

omit [CharZero F] in
/-- The two indices at one transporter reduce to the ratio for the
original compact torus and the original integral level. -/
theorem ratio_eq_classMass (A : CentralizerArrangement.{0,v,w,w'} L) (D : Cv.TorusModel)
    (c : (B₀.R y).orbit x) :
    (R.refinedIndex D c : ℝ≥0) / (R.originalIndex c : ℝ≥0) = R.classMass A := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F P.D
  let j₀ := rationalPoints.map (Cv.πD ≫ Cv.d)
  let : j₀.range.Normal := (coverGroup A Cv).1
  have he (g : rationalPoints Cv.cover) : g ∈ upperUnit D ↔
      rationalPoints.map (Cv.πD ≫ Cv.d) g ∈ originalUnit C := by
    change g ∈ D.S.integralPoints ↔ _
    rw [D.level, ← Cv.level]
    rfl
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  have hs := chart_stabilizer B₀ y x R.r R.Y hp R.lifts c
  have hcomm (g t : rationalPoints P.D) : g * t * g⁻¹ * t⁻¹ ∈ j₀.range :=
    Cv.isCover.exists_comp_eq_commutator g t
  have ht := (R.units c).intrinsic hs R.orbit.closed
    (continuous_rationalPointMap F (Cv.πD ≫ Cv.d).hom.hom) he
    C.model.isCompact_integralPoints_localField D.S.isCompact_integralPoints_localField
    (QuotientGroup.mk' j₀.range) (QuotientGroup.ker_mk' _) hcomm
  rw [R.units_eq, ← Subgroup.map_map] at ht
  exact ht

omit [CharZero F] in
theorem unitMass_eq (A : CentralizerArrangement.{0,v,w,w'} L) (D : Cv.TorusModel)
    (c : (B₀.R y).orbit x) : unitMass D R₀ (label B₀ y x c) = (R₀ x).classMass A := by
  rw [unitMass_label, ratio_eq_classMass _ A]

omit [CharZero F] in
/-- Invariance under changing both the refined label over one class and
its covering integral model. -/
theorem unitMass_independent (A : CentralizerArrangement.{0,v,w,w'} L) (D D' : Cv.TorusModel)
    (c c' : (B₀.R y).orbit x) :
    unitMass D R₀ (label B₀ y x c) = unitMass D' R₀ (label B₀ y x c') := by
  rw [unitMass_eq A, unitMass_eq A]

omit [CharZero F] in
/-- Interpret the index ratio as a volume when the original stabilizer has
compact mass one and the covering measures have the product normalization. -/
theorem NormalizedAt.class_mass (h : NormalizedAt R₀ m) (A : CentralizerArrangement.{0,v,w,w'} L)
    (hu : CompactUnit (R₀ x).orbit.dh) (c : (B₀.R y).orbit x) :
    0 < (R₀ x).classMass A ∧
      (m (label B₀ y x c)).dh (((R₀ x).units c).V : Set _) = ↑((R₀ x).classMass A) := by
  have he := h.mass A hu c
  rw [unitMass_eq A] at he
  exact he

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
