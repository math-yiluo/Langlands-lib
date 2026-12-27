import Langlands.Endoscopy.Weighted.CoverChartIndex

/-! # The compact mass of each transported covering measure -/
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

private def ratioAt (D : Cv.TorusModel) (R₀ : ∀ x, ClassChart B₀ y x)
    (z : Σ b, (B₀.R y).orbit b) : ℝ≥0 :=
  ((R₀ z.1).refinedIndex D z.2 : ℝ≥0) / ((R₀ z.1).originalIndex z.2 : ℝ≥0)

/-- The compact volume on the covering torus, computed on the original class
and its refined transporter. The count uses distinct covering unit orbits. -/
def unitMass (D : Cv.TorusModel) (R₀ : ∀ x, ClassChart B₀ y x) (i : X₀.I) : ℝ≥0 :=
  ratioAt D R₀ ((B₀.index y).symm i)

omit [CharZero F] in
theorem unitMass_label (c : (B₀.R y).orbit x) :
    unitMass D R₀ (label B₀ y x c) =
      ((R₀ x).refinedIndex D c : ℝ≥0) / ((R₀ x).originalIndex c : ℝ≥0) := by
  rw [unitMass, label, Equiv.symm_apply_apply]
  rfl

omit [CharZero F] in
/-- The index quotient is positive and computes the actual mass of the
largest compact subgroup. No equality of the two indices is required. -/
theorem NormalizedAt.mass (h : NormalizedAt R₀ m) (A : CentralizerArrangement.{0,v,w,w'} L)
    (hu : CompactUnit (R₀ x).orbit.dh) (c : (B₀.R y).orbit x) :
    0 < unitMass D R₀ (label B₀ y x c) ∧
      (m (label B₀ y x c)).dh (((R₀ x).units c).V : Set _) = ↑(unitMass D R₀ (label B₀ y x c)) := by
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
  let V := (R₀ x).units c
  let q := m (label B₀ y x c)
  have hc := continuous_rationalPointMap F (Cv.πD ≫ Cv.d).hom.hom
  have ho : ((R₀ x).originalIndex c : ℝ≥0∞) ≠ 0 := V.original_ne (R₀ x).orbit q he hs
    C.model.isCompact_integralPoints_localField hc (groupHaar_self C.model)
    (groupHaar_self D.S) hu (h x c)
  have hv : ((R₀ x).originalIndex c : ℝ≥0∞) * q.dh (V.V : Set _) =
      ↑((R₀ x).refinedIndex D c) := V.measure (R₀ x).orbit q he hs
    C.model.isCompact_integralPoints_localField D.S.isCompact_integralPoints_localField
    hc (groupHaar_self C.model) (groupHaar_self D.S) hu (h x c)
  have hm : q.dh (V.V : Set _) = ↑(unitMass D R₀ (label B₀ y x c)) := by
    have hz : ((R₀ x).originalIndex c : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp ho)
    rw [unitMass_label, ENNReal.coe_div hz, ENNReal.coe_natCast, ENNReal.coe_natCast, ← hv,
      mul_comm, ENNReal.mul_div_cancel_right ho (ENNReal.natCast_ne_top _)]
  refine ⟨?_, hm⟩
  let J₁ := upperUnit D
  let S₁ := stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c))
  have hl := V.largest' (J₁.toSubgroup.subgroupOf S₁)
    (q.closed.isClosedEmbedding_subtypeVal.isCompact_preimage D.S.isCompact_integralPoints_localField)
  have hopen : IsOpen (V.V : Set S₁) :=
    Subgroup.isOpen_mono hl (J₁.isOpen.preimage continuous_subtype_val)
  exact ENNReal.coe_pos.mp (hm ▸ hopen.measure_pos q.dh ⟨1, V.V.one_mem⟩)

omit [CharZero F] in
/-- Dividing by the computed mass standardizes all the covering tori. -/
theorem NormalizedAt.divide_unitMass (h : NormalizedAt R₀ m) (A : CentralizerArrangement.{0,v,w,w'} L)
    (hu : ∀ x, CompactUnit (R₀ x).orbit.dh) (i : X₀.I) :
    0 < unitMass D R₀ i ∧ CompactUnit ((unitMass D R₀ i)⁻¹ • (m i).dh) := by
  obtain ⟨⟨x,c⟩, rfl⟩ := (B₀.index y).surjective i
  obtain ⟨hp, he⟩ := h.mass A (hu x) c
  let V := (R₀ x).units c
  refine ⟨hp, V.V, V.compact', V.largest', ?_⟩
  rw [Measure.smul_apply, he, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul,
    inv_mul_cancel₀ hp.ne', ENNReal.coe_one]

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
