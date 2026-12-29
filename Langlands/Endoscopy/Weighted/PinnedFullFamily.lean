import Langlands.Endoscopy.Weighted.PinnedFullAverage
import Langlands.Endoscopy.Weighted.PinnedPositiveFamily

/-! # Positive subgroup normalization with full ambient matching -/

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


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular}

/-- The surviving twists of one regular argument with common original
positive mass, prior to the distinction between the two torus cases. -/
structure FullTwists (Q : InducedRegular.{a,b,d,0,e,0} F) (q : Q.L.rows.regular) where
  D : DiagramReference F
  G : GroupScheme (Spec (CommRingCat.of F))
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
  transfer : ∀ y, (position y).FullTransfer

namespace FullTwists
attribute [instance] affG classes
variable (A : FullTwists.{v,e,a,b,d,s} P j)

structure Ramified where
  chamber : ∀ y, (A.position y).shift.m.RationalChamber
  source : ∀ y, (A.position y).shift.n.UnramifiedTorus
  ramified : ∀ y, ¬ (A.position y).shift.m.UnramifiedTorus
  roots : ∀ y, (A.transfer y).chart.target.NeutralRoots

variable {A} in
theorem Ramified.zero (h : A.Ramified) : (P.sums j).transferred = 0 := by
  have he := PinnedLevi.ExponentialPosition.FullTransfer.transferred_zero
    A.position A.transfer h.chamber h.source h.ramified h.roots A.W.normalized A.neutral
  rw [P.divided_transfer] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast A.W.volume_pos.ne')

abbrev Tori (y : Fin A.n) := (A.position y).CoverTori A.W.normalized

def ratio (y : Fin A.n) : ℝ≥0 := (A.position y).twistRatio A.W.normalized

theorem ratio_pos (y : Fin A.n) : 0 < A.ratio y :=
  (A.position y).twistRatio_positive A.W.normalized

/-- The conversion from a compact-unit barred Lie sum to the original
group integral includes division by the volume before normalization. -/
def factor : ℝ≥0 := ((A.n : ℝ≥0)⁻¹ * ∑ y, (A.ratio y)⁻¹) / A.W.volume

theorem factor_pos : 0 < A.factor := by
  have hn : 0 < (A.n : ℝ≥0) := by exact_mod_cast A.S.pos
  exact div_pos (mul_pos (inv_pos.mpr hn) (Finset.sum_pos (fun y _ => inv_pos.mpr (A.ratio_pos y))
    ⟨⟨0, A.S.pos⟩, Finset.mem_univ _⟩)) A.W.volume_pos

theorem lower_order (y : Fin A.n) (B : A.Tori y) :
    B.lower.order = LieSumData.compactOrder A.W.torus A.W.toral := by
  let Z := (A.position y).shifted.geometry A.W.normalized.ω 1
  have : Smooth Z.P.D.X.hom := Z.Cv.isCover.isConnectedReductive.smooth
  obtain ⟨d⟩ := (Z.point B.c.1).transport (A.I.position A.K).2
    (A.W.normalized.arrangement Z.L)
  let r := A.S.label ⟨y,B.c.1⟩
  let f := (d.e.trans (A.S.shift ⟨y,B.c.1⟩).symm).trans (A.W.points r).symm
  exact LieSumData.compactOrder_equiv B.lower.maximal.1 A.W.toral (B.lower.points.trans f)

/-- Cancellation of the lower order takes place before summing over twists. -/
theorem twist_weight (y : Fin A.n) (B : A.Tori y) :
    (A.ratio y)⁻¹ / A.W.volume * A.W.positive =
      ((B.centerOrder : ℝ≥0) * B.upper.order)⁻¹ := by
  have hc : (LieSumData.compactOrder A.W.torus A.W.toral : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (LieSumData.compactOrder_pos A.W.toral).ne'
  have cancel (z c b : ℝ≥0) (lc : c ≠ 0) (lb : b ≠ 0) :
      (z / c)⁻¹ / (c * b) * b = z⁻¹ := by
    rw [inv_div, div_mul_eq_div_div, div_mul_cancel₀ _ lb, div_right_comm, div_self lc, one_div]
  rw [ratio, (A.transfer y).ratio_orders A.W.normalized B, A.lower_order y B]
  exact cancel _ _ _ hc A.W.pos.ne'

theorem factor_positive (B : ∀ y : Fin A.n, A.Tori y) :
    A.factor * A.W.positive = (A.n : ℝ≥0)⁻¹ *
      ∑ y, ((B y).centerOrder * ((B y).upper.order : ℝ≥0))⁻¹ := by
  unfold factor
  rw [mul_div_assoc, mul_assoc, Finset.sum_div, Finset.sum_mul]
  exact congrArg ((A.n : ℝ≥0)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => A.twist_weight y (B y))

variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {p : ℕ} {Q : InducedRegular.{a,b,d,0,e,0} U₀.F} {q : Q.L.rows.regular}
  {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U₀ p}

/-- Barred geometry is needed only for the ordinary Lie reduction. -/
structure Compared (B : FullTwists.{v,e,a,b,d,s} Q q)
    (C : CompactLieData.{0,u,l,z,a',b',i',j',k} U₀ p) where
  faces : ∀ y, (B.transfer y).BarredFaces B.W.normalized C
  charts : ∀ y, (faces y).StandardCharts B.neutral

variable {B : FullTwists.{v,e,a,b,d,s} Q q}

theorem Compared.transferred (h : B.Compared C) :
    (Q.sums q).transferred = (B.factor : ℂ) * C.ordinary := by
  have he := PinnedLevi.ExponentialPosition.FullTransfer.transferred_standard
    B.W.normalized B.neutral C B.position B.transfer h.faces h.charts
  rw [Q.divided_transfer] at he
  have hv : (B.W.volume : ℂ) ≠ 0 := by exact_mod_cast B.W.volume_pos.ne'
  apply mul_left_cancel₀ hv
  rw [he, factor, NNReal.coe_div, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hv]
  simp [ratio]

end FullTwists
end Unramified
end Langlands.Endoscopy.Weighted
