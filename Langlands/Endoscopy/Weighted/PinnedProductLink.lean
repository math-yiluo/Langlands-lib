import Langlands.Endoscopy.Weighted.PinnedPositiveFamily
import Langlands.Endoscopy.Weighted.TorusProductHaar

/-! # Local product measures at repeated Lie lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal ENNReal
namespace Langlands.Endoscopy.Weighted.Unramified.PinnedPositiveFamily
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
  (A : PinnedPositiveFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P i C)
  (B : PinnedPositiveFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} Q j D)

/-- Realize the stabilizers of a Lie row and their Haar measures on a
single torus. At each twist give the local comparison from the center
and the covering stabilizer of one refined class. -/
structure ProductRow (L : LieEvaluation.{0,a',b',i',j',k} U.F) (x : L.α) where
  T : CommGroupScheme (Spec (CommRingCat.of U.F))
  [aff : IsAffine T.X.left]
  toral : IsTorus T.toGrp
  ident : (L.data x).TorusIdentifications T
  dt : pointMeasure T
  induced : LieSumData.InducedByTorus ident dt (L.measures x)
  tori : ∀ y : Fin A.n, A.normalized.TwistTori y
  product : ∀ y, TorusProductHaar (tori y).red.centerTorus (tori y).upper.torus T dt

attribute [instance] ProductRow.aff

namespace ProductRow
variable {A} {L : LieEvaluation.{0,a',b',i',j',k} U.F} {x : L.α}
  (R : A.ProductRow L x)

include R in
theorem positive (c : (L.data x).C) :
    (L.measures x).dt c ((L.data x).positiveSet c) = ↑(A.factor * A.W.positive) := by
  let h := fun y => ((R.tori y).centerOrder * ((R.tori y).upper.order : ℝ≥0))⁻¹
  have he (y : Fin A.n) : (L.measures x).dt c ((L.data x).positiveSet c) = ↑(h y) :=
    (R.induced.positive_mass R.toral c).trans
      ((R.product y).positive_mass (R.tori y).red.torus (R.tori y).upper.maximal.1 R.toral)
  let y₀ : Fin A.n := ⟨0, A.S.pos⟩
  have same (y : Fin A.n) : h y = h y₀ := ENNReal.coe_injective ((he y).symm.trans (he y₀))
  have hn : (A.n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr A.S.pos.ne'
  rw [A.factor_positive R.tori]
  refine (he y₀).trans (congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) ?_)
  change h y₀ = (A.n : ℝ≥0)⁻¹ * ∑ y, h y
  rw [Finset.sum_congr rfl (fun y _ => same y), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end ProductRow

/-- The geometric comparison inside a stable Lie evaluation. No equalities
of quotient integrals or volume factors are required. -/
structure TowerLink (L R : LieEvaluation.{0,a',b',i',j',k} U.F) where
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
def TowerLink.transport {L R : LieEvaluation.{0,a',b',i',j',k} U.F}
    (H : A.TowerLink B L R) (hm : A.W.positive = B.W.positive) :
    L.VolumeTransport R A.factor B.factor where
  relates := H.relates
  matches_towers := H.towers
  root := H.root
  rows x y h := by
    let _ := H.t2 x y h
    let _ := H.countable x y h
    let _ := H.invariant x y h
    let M := H.left x y h
    refine LieEvaluation.volumeChartOfPositive A.factor_pos B.factor_pos M.toral M.ident
      (H.classes x y h) (H.vertices x y h) A.W.pos M.positive ?_
    intro c
    rw [hm]
    exact (H.right x y h).positive _

/-- Indexing and local Haar transport for an induced lift appearing
on both sides of a step in stable subtraction. -/
structure ProductLink (q : C.X.twisted.inducedElliptic) (r : D.X.twisted.inducedElliptic) where
  levis : C.X.Epsilon q.val ≃ D.X.Epsilon r.val
  determinant : ∀ L, C.X.dJ q.val L = D.X.dJ r.val (levis L)
  index : ∀ L, (C.X.twisted.induced q.val).relIndex (C.C.Z q.val L ⊓ C.X.twisted.M') =
    (D.X.twisted.induced r.val).relIndex (D.C.Z r.val (levis L) ⊓ D.X.twisted.M')
  towers : ∀ L, C.X.dJ q.val L ≠ 0 → A.TowerLink B (C.stable q L) (D.stable r (levis L))

variable {A B} in
def ProductLink.haar {q : C.X.twisted.inducedElliptic} {r : D.X.twisted.inducedElliptic}
    (H : A.ProductLink B q r) (hm : A.W.positive = B.W.positive) :
    C.HaarLink D q r A.factor B.factor where
  levis := H.levis
  determinant := H.determinant
  index := H.index
  charts L h := (H.towers L h).transport hm

end Langlands.Endoscopy.Weighted.Unramified.PinnedPositiveFamily
