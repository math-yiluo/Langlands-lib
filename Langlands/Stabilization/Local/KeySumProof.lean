import Langlands.Stabilization.Local.KeySum

/-! # Factorization and cancellation in an isolated expansion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.KeySum

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

private theorem transport (cov : PadicKey.Covariance.{0})
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {G M : SourceSpace k}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
    (laws : DescentLaws.{0}) (f : Epsilon.tests00 G.tests q X) (a : ℂ)
    {Y W : StableSpace k} {A : LocalMatching M Y} {p : A.N.rows Y.E}
    {B : LocalMatching M W} {r : B.N.rows W.E} (rel : Related A p B r)
    (h : epsilonRow C q X A p f = a * auxiliaryValue A p (L.constant laws f.val)) :
    epsilonRow C q X B r f = a * auxiliaryValue B r (L.constant laws f.val) := by
  have hc := cov C q X laws f a A p
  cases rel with
  | same => exact h
  | shift r z hg => exact (hc.1 r z hg).mpr h
  | change B r T I hn hp => exact (hc.2 B T I hn r hp).mpr h

variable {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}

private theorem arch {B : OutsideUnits.Class V} (U : Infinite B) (hp : U.product ≠ 0) :
    U.total = (∑ v, U.ratio v) * U.product := by
  rw [Infinite.total, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have h : U.ordinary v ≠ 0 := (Finset.prod_ne_zero_iff.mp hp) v hv
  rw [Infinite.ratio, Infinite.product, ← Finset.univ.mul_prod_erase U.ordinary hv,
    ← mul_assoc, div_mul_cancel₀ _ h]

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {S : Family R V}

private theorem agree (cov : PadicKey.Covariance.{0}) {s : S.Multipliers} (hs : Key s)
    {P : SumData S} {f : S.Test} {T : Finset P.J} {x : P.J} (h : P.Isolated f T x)
    (j : P.J) (hj : j ∈ T) :
    (∀ i, value (P.row j) s i = value (P.row x) s i) ∧
    ∀ v, (P.U j).ratio v = (P.U x).ratio v := by
  have hnj : P.constant f j ≠ 0 := (h.common j hj).symm ▸ h.detected
  constructor
  · intro i
    have hn : c (P.row j) i (f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hnj) i (Finset.mem_univ i)
    have step (d : S.Point) : defect d i (f i) = value d s i * c d i (f i) :=
      (hs i).2 (d.e i) (d.p i) (f i)
    apply mul_right_cancel₀ hn
    refine (step (P.row j)).symm.trans ?_
    exact transport cov (S.C i) (S.B i).index (Twisted.exceptional (S.A i).t (S.B i).P.value)
      S.laws (f i) (value (P.row x) s i) (h.finite j hj i) (step (P.row x))
  · intro v
    have nz (k : P.J) (hk : P.constant f k ≠ 0) : (P.U k).ordinary v ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hk) v (Finset.mem_univ v)
    exact (div_eq_div_iff (nz j hnj) (nz x h.detected)).mpr (h.infinite j hj v)

private theorem term (tensor : FiniteEpsilon.Statement) (aux : AlmostAuxiliaryRestriction.{0})
    {s : S.Multipliers} (hs : Key s) (P : SumData S) (f : S.Test) (j : P.J) :
    P.expansion.term f j =
      (P.weight j : ℂ) * (P.B j).outside * (P.U j).product *
        ((∑ i, value (P.row j) s i) * ∏ i, c (P.row j) i (f i)) +
      (P.weight j : ℂ) * (P.B j).outside * (P.U j).total * ∏ i, c (P.row j) i (f i) := by
  have ht := tensor aux S (P.row j)
  change (P.weight j : ℂ) * (P.B j).outside * (P.U j).product *
      transfer (P.row j) (S.total (PiTensorProduct.tprod ℂ f)) +
    (P.weight j : ℂ) * (P.B j).outside * (P.U j).total *
      transfer (P.row j) (S.constants (PiTensorProduct.tprod ℂ f)) = _
  rw [(ht.2.2 s hs).2, ht.1]

theorem keySum : Statement := by
  intro tensor aux cov outside unit laws F _ _ G M _ _ _ _ D E R V S P s hs f T x h
  have ha := agree cov hs h
  have hn : P.coefficient T ≠ 0 :=
    ((outside unit laws).2 T P.B P.weight h.good
      ⟨x, h.chosen, h.unramified, h.positive⟩).2.2
  have heq : P.expansion.sum f = P.balance s x * P.constant f x * P.coefficient T := by
    have reduce : P.expansion.sum f = ∑ j ∈ T, P.expansion.term f j := by
      symm
      apply Finset.sum_subset h.subset
      intro j hj hj'
      obtain ⟨i, hi⟩ := h.excluded j hj hj'
      have hz : (∏ i, c (P.row j) i (f i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [term tensor aux hs, hz, mul_zero, mul_zero, mul_zero, add_zero]
    rw [reduce, SumData.coefficient, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hnj : P.constant f j ≠ 0 := (h.common j hj).symm ▸ h.detected
    have hb : P.balance s j = P.balance s x := by
      unfold SumData.balance
      rw [funext (ha j hj).1, funext (ha j hj).2]
    rw [← hb, ← h.common j hj, term tensor aux hs,
      arch (P.U j) (left_ne_zero_of_mul hnj), SumData.balance, SumData.constant]
    ring
  refine ⟨ha, hn, heq, ?_⟩
  rw [heq, mul_eq_zero, mul_eq_zero]
  simp only [hn, h.detected, or_false]

end Langlands.Stabilization.Local.KeySum
