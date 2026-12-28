import Langlands.Endoscopy.Weighted.PositiveAmbient
import Langlands.Endoscopy.Weighted.PinnedHaarExpansion
import Langlands.Endoscopy.Weighted.PinnedTwistOrders
import Langlands.Endoscopy.Weighted.TorusOrderDescent

/-! # The positive subgroup factor in the pinned expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v e a b d s u l z a' b' i' j' k

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X

theorem LieSumData.compactOrder_equiv {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [IsAffine U.X.left] (ht : IsTorus T.toGrp) (hu : IsTorus U.toGrp)
    (f : rationalPoints T.toGrp ≃ₜ* rationalPoints U.toGrp) :
    compactOrder T ht = compactOrder U hu := by
  let B : TorusFixedPoints T U 1 :=
    { i := f.toMulEquiv.toMonoidHom
      closed := f.toHomeomorph.isClosedEmbedding
      σ := MonoidHom.id _
      cont := continuous_id
      period := fun _ => rfl
      fixed := fun y => iff_of_true rfl (f.surjective y) }
  have h : Function.Surjective B.i := f.surjective
  unfold compactOrder
  rw [← B.positive_comap ht hu rfl, ← B.compact_comap ht hu,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective h]

end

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

variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {p : ℕ} {Q : InducedRegular.{a,b,d,0,e,0} U₀.F} {q : Q.L.rows.regular}
  {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U₀ p}

/-- Pin the twists after normalizing the connected Haar measures of
the given regular row. The original positive mass is retained. -/
structure PinnedPositiveFamily (Q : InducedRegular.{a,b,d,0,e,0} U₀.F) (q : Q.L.rows.regular)
    (C : CompactLieData.{0,u,l,z,a',b',i',j',k} U₀ p) where
  D : DiagramReference U₀.F
  G : GroupScheme (Spec (CommRingCat.of U₀.F))
  [affG : IsAffineHom G.X.hom]
  X : Type v
  B : TwistedSpace (rationalPoints G) X
  U : TwistedUnit B
  m : D.G ⟶ G
  V : TwistedUnit Q.R.space
  T : TwistedLeviModel B U m
  E : TwistChart U V
  W : PositiveAmbient q T E
  I : PinnedLevi T W.chart
  K : PinnedField T
  neutral : (Q.divideAt q W.volume W.volume_pos).L.NeutralConjugacy
  n : ℕ
  J : Type s
  [classes : Fintype J]
  S : SurvivingClasses (Q.divideAt q W.volume W.volume_pos)
    (Q.dividedIndex q W.volume W.volume_pos) (fun _ : Fin n => J)
  position : ∀ y, PinnedLevi.ExponentialPosition I K S y
  transfer : ∀ y, (position y).Transfer
  faces : ∀ y, (transfer y).BarredFaces W.normalized C
  charts : ∀ y, (faces y).StandardCharts neutral

namespace PinnedPositiveFamily
attribute [instance] affG classes
variable (A : PinnedPositiveFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} Q q C)

def normalized : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k}
    (Q.divideAt q A.W.volume A.W.volume_pos)
    (Q.dividedIndex q A.W.volume A.W.volume_pos) C where
  D := A.D
  G := A.G
  affG := A.affG
  X := A.X
  B := A.B
  U := A.U
  m := A.m
  V := A.V
  T := A.T
  E := A.W.chart
  I := A.I
  K := A.K
  W := A.W.normalized
  neutral := A.neutral
  n := A.n
  J := A.J
  classes := A.classes
  S := A.S
  position := A.position
  transfer := A.transfer
  faces := A.faces
  charts := A.charts

def factor : ℝ≥0 := A.normalized.volumeFactor / A.W.volume

theorem factor_pos : 0 < A.factor :=
  div_pos A.normalized.volumeFactor_pos A.W.volume_pos

theorem transferred : (Q.sums q).transferred = (A.factor : ℂ) * C.ordinary := by
  have he := A.normalized.transferred
  rw [Q.divided_transfer, ← A.normalized.coe_volumeFactor] at he
  have hv : (A.W.volume : ℂ) ≠ 0 := by exact_mod_cast A.W.volume_pos.ne'
  apply mul_left_cancel₀ hv
  rw [he, factor, NNReal.coe_div, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hv]

theorem lower_order (y : Fin A.n) (B : A.normalized.TwistTori y) :
    B.lower.order = LieSumData.compactOrder A.W.torus A.W.toral := by
  let Z := (A.position y).shifted.geometry A.W.normalized.ω 1
  have : Smooth Z.P.D.X.hom := Z.Cv.isCover.isConnectedReductive.smooth
  obtain ⟨d⟩ := (Z.point B.c.1).transport (A.I.position A.K).2
    (A.W.normalized.arrangement Z.L)
  let r := A.S.label ⟨y,B.c.1⟩
  let f := (d.e.trans (A.S.shift ⟨y,B.c.1⟩).symm).trans (A.W.points r).symm
  exact LieSumData.compactOrder_equiv B.lower.maximal.1 A.W.toral (B.lower.points.trans f)

/-- The lower compact index cancels against the change of the
original centralizer measure, separately at every twist. -/
theorem twist_weight (y : Fin A.n) (B : A.normalized.TwistTori y) :
    (A.normalized.ratio y)⁻¹ / A.W.volume * A.W.positive =
      ((B.centerOrder : ℝ≥0) * B.upper.order)⁻¹ := by
  have h : (LieSumData.compactOrder A.W.torus A.W.toral : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (LieSumData.compactOrder_pos A.W.toral).ne'
  have cancel (c z b : ℝ≥0) (hc : c ≠ 0) (hb : b ≠ 0) :
      (z / c)⁻¹ / (c * b) * b = z⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    calc
      _ = (c * c⁻¹) * (b⁻¹ * b) * z⁻¹ := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hc, inv_mul_cancel₀ hb, one_mul, one_mul]
  rw [B.ratio, A.lower_order y B]
  exact cancel _ _ _ h A.W.pos.ne'

theorem factor_positive (B : ∀ y : Fin A.n, A.normalized.TwistTori y) :
    A.factor * A.W.positive = (A.n : ℝ≥0)⁻¹ *
      ∑ y, ((B y).centerOrder * ((B y).upper.order : ℝ≥0))⁻¹ := by
  unfold factor PinnedStandardFamily.volumeFactor
  rw [mul_div_assoc, mul_assoc, Finset.sum_div, Finset.sum_mul]
  exact congrArg ((A.n : ℝ≥0)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => A.twist_weight y (B y))

end PinnedPositiveFamily
end Unramified
end Langlands.Endoscopy.Weighted
