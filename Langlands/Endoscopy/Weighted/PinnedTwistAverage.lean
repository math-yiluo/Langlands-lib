import Langlands.Endoscopy.Weighted.PinnedClassMass
import Langlands.Endoscopy.Weighted.StableMeasureProof

/-! # Transfer against standard barred rows with the covering volumes retained -/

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

open scoped NNReal

namespace LieDescentRow
universe t₀ a₀ b₀ i₀ j₀ k₀
variable {F : Type t₀} [Field F] (B : LieDescentRow.{t₀,a₀,b₀,i₀,j₀,k₀} F)

/-- Multiply the stabilizer measures by a common number. This leaves
the face determinant and all transfer factors unchanged. -/
def scaleStabilizer (v : ℝ≥0) (hv : 0 < v) : LieDescentRow F :=
  { B with m := B.m.divide v⁻¹ (inv_pos.mpr hv) }

theorem scaleStabilizer_dt (v : ℝ≥0) (hv : 0 < v) (c : B.D.C) :
    (B.scaleStabilizer v hv).m.dt c = v • B.m.dt c := by
  change (v⁻¹)⁻¹ • B.m.dt c = _
  rw [inv_inv]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem scaleStabilizer_value (v : ℝ≥0) (hv : 0 < v) :
    (B.scaleStabilizer v hv).value = (v : ℂ)⁻¹ * B.value := by
  change B.scalar * B.D.value (B.scaleStabilizer v hv).m B.factor = _
  rw [LieSumData.value_scale _ B.m _ hv (B.scaleStabilizer_dt v hv), mul_left_comm]
  rfl

open scoped Classical in
theorem Fibres.sum_eq {Λ R : Type*} [Fintype Λ] [Fintype R]
    {W : Λ → LieDescentRow.{t₀,a₀,b₀,i₀,j₀,k₀} F} {J : R → ℂ} (h : Fibres W J) :
    ∑ r, J r = ∑ L, (W L).value := by
  apply LieDescentRow.sum_eq W
  let : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  obtain ⟨f, hf⟩ := h
  refine ⟨1, one_pos, fun L _ => f L, fun r => ?_⟩
  simpa only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] using hf r

end LieDescentRow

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
universe u l z a' b' i' j' k'
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {D : DiagramReference U₀.F} {Q : InducedRegular.{a,b,d,0,w',0} U₀.F}
  {G : GroupScheme (Spec (CommRingCat.of U₀.F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor
open scoped GeometricLie

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)

attribute [local instance] finiteTypeUpper
namespace Transfer
variable {A} (R : A.Transfer) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
  {p : ℕ} (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)
variable [Fintype J]

include R hn in
theorem twistRatio_pos : 0 < A.twistRatio W := by
  let U₁ := R.combined W hn
  obtain ⟨Z, m₁, N, hm, _, _⟩ := U₁.expansion
  obtain ⟨x, _⟩ := A.row.reps.covers _ A.shift.base_mem
  let c : A.shifted.Index := ⟨x, Quotient.mk _ ⟨A.row.x x, 1, one_smul _ _⟩⟩
  rw [← R.combined_mass W hn c]
  exact (hm.divide_unitMass U₁.A U₁.volume c).1

namespace BarredFaces
variable {R W C} (H : R.BarredFaces W C)

/-- Only the barred rows use the mass-one normalization. The measures
on the cover are determined by the group descent. -/
structure StandardCharts where
  standard : ∀ r, (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 →
    (C.barredRow r).m.Standard
  charts : ∀ Z : (R.combined W hn).Z.Heights, ∀ r,
    (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 → ∀ c : A.shifted.Index,
      Nonempty (((Z.rows (R.combined W hn).X₀ (H.spaces.faces r)).row).VertexChart
        (C.barredRow r).D c (H.classes hn r c))

variable {H hn}
set_option maxHeartbeats 5500000 in
theorem StandardCharts.identifies (P : H.StandardCharts hn) :
    (R.combined W hn).Identifies
      (fun r => (C.barredRow r).scaleStabilizer (A.twistRatio W) (R.twistRatio_pos W hn)) := by
  refine ⟨rfl, ?_⟩
  intro Z m₁ N hm
  refine ⟨H.spaces.faces, fun r => ⟨?_⟩⟩
  refine { scalar := H.spaces.scalar r
           classes := H.classes hn r
           factor := H.factor hn r
           coord := ?_ }
  intro hr c
  let U₁ := R.combined W hn
  let t : U₁.A.faceIndices := H.spaces.faces r
  let F₁ := (N.family (fun _ => U₁.factor)).W t
  let χ := (U₁.Z.cell t).χ
  have : T2Space U₀.F := Langlands.BruhatTits.localField_t2Space U₀.F
  let : T2Space F₁.D.G := rationalPoint_t2Space U₀.F (U₁.D.S.cellLevi χ)
  let : SecondCountableTopology F₁.D.G := rationalPoint_secondCountableTopology U₀.F (U₁.D.S.cellLevi χ)
  have hL := dynamicCentralizerReductive U₀.F U₁.Cv.cover U₁.Cv.group (U₁.D.S.genericCocharacter χ)
    (U₁.D.S.cellLevi χ) (U₁.D.S.cellLeviHom χ) (U₁.D.S.cellLeviHom_closed χ)
    (U₁.D.S.isRepresentedBy_cellLeviHom χ)
  let : F₁.D.dg.IsMulRightInvariant := haar_right hL ((U₁.Z.cell t).points U₁.X₀).dl
  have hv := R.twistRatio_pos W hn
  let B₁ := (C.barredRow r).scaleStabilizer (A.twistRatio W) hv
  have h₁ (i : A.shifted.Index) : CompactUnit ((A.twistRatio W)⁻¹ • F₁.m.dt i) := by
    rw [← R.combined_mass W hn i]
    exact (hm.face_mass U₁.volume N t i).2
  have h₂ (i : A.shifted.Index) : CompactUnit ((A.twistRatio W)⁻¹ • B₁.m.dt (H.classes hn r i)) := by
    unfold B₁
    rw [LieDescentRow.scaleStabilizer_dt, inv_smul_smul₀ hv.ne']
    exact P.standard r hr _
  exact LieSumData.VertexChart.matchedCoordinates (A := F₁) (B := B₁)
    (H.classes hn r) (fun _ => A.twistRatio W) (fun _ => hv) h₁ h₂ c
    (Classical.choice (P.charts Z r hr c))

/-- The entire contribution at one twist, retaining the component
indices in the fibres and the reciprocal compact volume in the sum. -/
theorem StandardCharts.contribution (P : H.StandardCharts hn) :
    ∑ r, S.classContribution y r = (A.twistRatio W : ℂ)⁻¹ * C.ordinary := by
  have h := (R.combined W hn).fibres _ P.identifies
  rw [h.sum_eq, C.ordinary_rows, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => (C.barredRow r).scaleStabilizer_value _ _)

end BarredFaces

/-- With mass one on the barred stabilizers the coefficient is the
average of the reciprocal covering volumes at the surviving twists. -/
theorem transferred_standard (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).Transfer)
    (H : ∀ y, (R₁ y).BarredFaces W C) (P : ∀ y, (H y).StandardCharts hn) :
    (Q.sums q).transferred =
      ((n : ℂ)⁻¹ * ∑ y, ((A₁ y).twistRatio W : ℂ)⁻¹) * C.ordinary := by
  change ∑ r, Q.transferTerm q r = _
  have h := S.average_classContribution (Q.comparison unitEvaluation.2.2 movingOrder)
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
  exact congrArg ((n : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => (P y).contribution)

end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
