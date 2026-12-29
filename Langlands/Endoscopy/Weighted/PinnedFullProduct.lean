import Langlands.Endoscopy.Weighted.PinnedFullFamily
import Langlands.Endoscopy.Weighted.TorusProductHaar

/-! # Mean of the product measures and stable Lie comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal ENNReal
namespace Langlands.Endoscopy.Weighted.Unramified.FullTwists
open MeasureTheory Langlands.AlgebraicGeometry.PointTopology
open GroupScheme RationalLie CentralProjection Langlands.Ngo.Nonstandard

universe v e a b d s u l z a' b' i' j' k
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P Q : InducedRegular.{a,b,d,0,e,0} U.F} {i : P.L.rows.regular}
  {j : Q.L.rows.regular} {C D : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}
  (A : FullTwists.{v,e,a,b,d,s} P i) (B : FullTwists.{v,e,a,b,d,s} Q j)

private local instance (T : CommGroupScheme (Spec (CommRingCat.of U.F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology U.F T.X
private local instance (T : CommGroupScheme (Spec (CommRingCat.of U.F))) [IsAffine T.X.left] :
    MeasurableSpace (rationalPoints T.toGrp) := borel _

/-- Local product comparisons with a single torus. The measure on it can
vary with the twist, even at a fixed argument. -/
structure ProductMeasures where
  T : CommGroupScheme (Spec (CommRingCat.of U.F))
  [aff : IsAffine T.X.left]
  toral : IsTorus T.toGrp
  tori : ∀ y : Fin A.n, A.Tori y
  dt : Fin A.n → pointMeasure T
  product : ∀ y, TorusProductHaar (tori y).red.centerTorus (tori y).upper.torus T (dt y)

attribute [instance] ProductMeasures.aff

namespace ProductMeasures
variable {A} (M : A.ProductMeasures)

def mean : pointMeasure M.T := (A.n : ℝ≥0)⁻¹ • ∑ y, M.dt y

theorem mean_apply (s : Set (rationalPoints M.T.toGrp)) :
    M.mean s = ↑((A.n : ℝ≥0)⁻¹) * ∑ y, M.dt y s := by
  rw [mean, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.finsetSum_apply]

theorem mean_of_constant (dt : pointMeasure M.T) (h : ∀ y, M.dt y = dt) : M.mean = dt := by
  have hn : (A.n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr A.S.pos.ne'
  ext s _
  rw [mean_apply, Finset.sum_congr rfl (fun y _ => congrArg (fun d : pointMeasure M.T => d s) (h y)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul, inv_mul_cancel₀ hn, ENNReal.coe_one, one_mul]

theorem positive :
    M.mean (torusPositive M.T M.toral : Set (rationalPoints M.T.toGrp)) = ↑(A.factor * A.W.positive) := by
  rw [M.mean_apply, A.factor_positive M.tori, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun y _ =>
    (M.product y).positive_mass (M.tori y).red.torus (M.tori y).upper.maximal.1 M.toral

end ProductMeasures

/-- The Lie stabilizer measures are transported from the average torus measure. -/
structure ProductRow (L : LieEvaluation.{0,a',b',i',j',k} U.F) (x : L.α) where
  model : A.ProductMeasures
  ident : (L.data x).TorusIdentifications model.T
  induced : LieSumData.InducedByTorus ident model.mean (L.measures x)

variable {A} in
theorem ProductRow.positive {L : LieEvaluation.{0,a',b',i',j',k} U.F} {x : L.α}
    (R : A.ProductRow L x) (c : (L.data x).C) :
    (L.measures x).dt c ((L.data x).positiveSet c) = ↑(A.factor * A.W.positive) :=
  (R.induced.positive_mass R.model.toral c).trans R.model.positive

/-- Match the ordinary rows in the recursive stable sums. -/
structure ProductTower (L R : LieEvaluation.{0,a',b',i',j',k} U.F) where
  relates : L.α → R.α → Prop
  towers : L.tower.Matches R.tower relates (fun _ _ => 1)
  root : relates L.root R.root
  left : ∀ x y, relates x y → A.ProductRow L x
  right : ∀ x y, relates x y → B.ProductRow R y
  t2 : ∀ x y, relates x y → T2Space (L.data x).G
  countable : ∀ x y, relates x y → SecondCountableTopology (L.data x).G
  invariant : ∀ x y, relates x y → (L.data x).dg.IsMulRightInvariant
  classes : ∀ x y, relates x y → (L.data x).C ≃ (R.data y).C
  vertices : ∀ x y (h : relates x y) c, (L.data x).VertexChart (R.data y) c (classes x y h c)

variable {A B} in
def ProductTower.transport {L R : LieEvaluation.{0,a',b',i',j',k} U.F}
    (H : A.ProductTower B L R) (hm : A.W.positive = B.W.positive) :
    L.VolumeTransport R A.factor B.factor where
  relates := H.relates
  matches_towers := H.towers
  root := H.root
  rows x y h := by
    let _ := H.t2 x y h
    let _ := H.countable x y h
    let _ := H.invariant x y h
    let M := H.left x y h
    refine LieEvaluation.volumeChartOfPositive A.factor_pos B.factor_pos M.model.toral M.ident
      (H.classes x y h) (H.vertices x y h) A.W.pos M.positive ?_
    intro c
    rw [hm]
    exact (H.right x y h).positive _

/-- Compare the two occurrences of a lift, retaining every relative index. -/
structure ProductLink (C D : CompactLieData.{0,u,l,z,a',b',i',j',k} U p)
    (q : C.X.twisted.inducedElliptic) (r : D.X.twisted.inducedElliptic) where
  levis : C.X.Epsilon q.val ≃ D.X.Epsilon r.val
  determinant : ∀ L, C.X.dJ q.val L = D.X.dJ r.val (levis L)
  index : ∀ L, (C.X.twisted.induced q.val).relIndex (C.C.Z q.val L ⊓ C.X.twisted.M') =
    (D.X.twisted.induced r.val).relIndex (D.C.Z r.val (levis L) ⊓ D.X.twisted.M')
  towers : ∀ L, C.X.dJ q.val L ≠ 0 → A.ProductTower B (C.stable q L) (D.stable r (levis L))

variable {A B} in
def ProductLink.haar {q : C.X.twisted.inducedElliptic} {r : D.X.twisted.inducedElliptic}
    (H : A.ProductLink B C D q r) (hm : A.W.positive = B.W.positive) :
    C.HaarLink D q r A.factor B.factor where
  levis := H.levis
  determinant := H.determinant
  index := H.index
  charts L h := (H.towers L h).transport hm

end Langlands.Endoscopy.Weighted.Unramified.FullTwists
