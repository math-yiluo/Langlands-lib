import Langlands.Endoscopy.Weighted.PinnedFullMass
import Langlands.Endoscopy.Weighted.PinnedFullBarred
import Langlands.Endoscopy.Weighted.PinnedTwistAverage

/-! # Barred comparison with the stabilizer volume in the full cover -/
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

universe u l z a' b' i' j' k'

namespace TwistPresentation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,w',0} F} {q : Q.L.rows.regular}
  {S : SurvivingClasses Q q J} {y : Fin n} (U₁ : TwistPresentation.{v,w,w',k,a,b,d,s} S y)
  {Λ : Type z} (B : Λ → LieDescentRow.{0,a',b',i',j',k'} F)
  (faces : Λ ≃ U₁.A.faceIndices) (classes : ∀ r, U₁.X₀.I ≃ (B r).D.C)

/-- Geometric data on contributing faces. Standard measures are required only
on the comparison rows. The covering measures come from descent. -/
structure StandardFaces where
  standard : ∀ r, U₁.A.faceScalar (faces r) ≠ 0 → (B r).m.Standard
  charts : ∀ Z : U₁.Z.Heights, ∀ r, U₁.A.faceScalar (faces r) ≠ 0 → ∀ c : U₁.X₀.I,
    Nonempty (((Z.rows U₁.X₀ (faces r)).row).VertexChart (B r).D c (classes r c))

variable {U₁ B faces classes}

set_option maxHeartbeats 5200000 in
theorem StandardFaces.identifies (P : U₁.StandardFaces B faces classes)
    (hκ : U₁.B₀.κ y = 1) (hs : ∀ r, (B r).scalar = U₁.A.faceScalar (faces r))
    (hf : ∀ r, U₁.A.faceScalar (faces r) ≠ 0 → ∀ c, (B r).factor (classes r c) = U₁.factor c)
    {m : ℝ≥0} (hv : 0 < m)
    (mass : ∀ c, ClassChart.unitMass (X₀ := U₁.X₀) (B₀ := U₁.B₀) (y := y) U₁.D U₁.R c = m) :
    U₁.Identifies (fun r => (B r).scaleStabilizer m hv) := by
  refine ⟨hκ, ?_⟩
  intro Z m₁ N hm
  refine ⟨faces, fun r => ⟨?_⟩⟩
  refine { scalar := hs r, classes := classes r, factor := hf r, coord := ?_ }
  intro hr c
  let t : U₁.A.faceIndices := faces r
  let F₁ := (N.family (fun _ => U₁.factor)).W t
  let χ := (U₁.Z.cell t).χ
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space F₁.D.G := rationalPoint_t2Space F (U₁.D.S.cellLevi χ)
  let : SecondCountableTopology F₁.D.G := rationalPoint_secondCountableTopology F (U₁.D.S.cellLevi χ)
  have hL := dynamicCentralizerReductive F U₁.Cv.cover U₁.Cv.group (U₁.D.S.genericCocharacter χ)
    (U₁.D.S.cellLevi χ) (U₁.D.S.cellLeviHom χ) (U₁.D.S.cellLeviHom_closed χ)
    (U₁.D.S.isRepresentedBy_cellLeviHom χ)
  let : F₁.D.dg.IsMulRightInvariant := haar_right hL ((U₁.Z.cell t).points U₁.X₀).dl
  let B₁ := (B r).scaleStabilizer m hv
  have h₁ (i : U₁.X₀.I) : CompactUnit (m⁻¹ • F₁.m.dt i) := by
    rw [← mass i]
    exact (hm.face_mass U₁.volume N t i).2
  have h₂ (i : U₁.X₀.I) : CompactUnit (m⁻¹ • B₁.m.dt (classes r i)) := by
    unfold B₁
    rw [LieDescentRow.scaleStabilizer_dt, inv_smul_smul₀ hv.ne']
    exact P.standard r hr _
  exact LieSumData.VertexChart.matchedCoordinates (A := F₁) (B := B₁)
    (classes r) (fun _ => m) (fun _ => hv) h₁ h₂ c (Classical.choice (P.charts Z r hr c))

end TwistPresentation

namespace PinnedLevi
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
namespace FullTransfer
variable {A} (R : A.FullTransfer) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
  {p : ℕ} (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)
variable [Fintype J]

namespace BarredFaces
variable {R W C} (H : R.BarredFaces W C)

abbrev StandardCharts :=
  (R.combined W hn).StandardFaces C.barredRow H.spaces.faces (H.classes hn)

variable {H hn}

theorem scaled (P : H.StandardCharts hn) :
    (R.combined W hn).Identifies
      (fun r => (C.barredRow r).scaleStabilizer (A.twistRatio W) (A.twistRatio_positive W)) :=
  P.identifies rfl H.spaces.scalar (H.factor hn) (A.twistRatio_positive W) (R.combined_mass W hn)

theorem contribution (P : H.StandardCharts hn) :
    ∑ r, S.classContribution y r = (A.twistRatio W : ℂ)⁻¹ * C.ordinary := by
  have h := (R.combined W hn).fibres _ (scaled (H := H) P)
  rw [h.sum_eq, C.ordinary_rows, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => (C.barredRow r).scaleStabilizer_value _ _)

end BarredFaces

/-- The mean of reciprocal covering masses multiplies the ordinary Lie sum. -/
theorem transferred_standard (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (H : ∀ y, (R₁ y).BarredFaces W C) (P : ∀ y, (H y).StandardCharts hn) :
    (Q.sums q).transferred =
      ((n : ℂ)⁻¹ * ∑ y, ((A₁ y).twistRatio W : ℂ)⁻¹) * C.ordinary := by
  change ∑ r, Q.transferTerm q r = _
  have h := S.average_classContribution (Q.comparison unitEvaluation.2.2 movingOrder)
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
  exact congrArg ((n : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ =>
    BarredFaces.contribution (H := H y) (P y))

end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
