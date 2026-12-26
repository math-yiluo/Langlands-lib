import Langlands.Stabilization.Geometric.UnipotentInductionMatrix

/-! # Weighted integrals on the Levi interval -/

noncomputable section
open Langlands.Global Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

/-- Compute the restricted induction matrix when the Levi case is
presented as a separate member of the interval. -/
def LeviInduction.restrictedAt (I : LeviInduction A) {B : CoefficientCase.{u,v,w,r} F}
    (h : I.M = B) {Y : A.Enlargement S} {Z : B.Enlargement S}
    (P : UnipotentSeries.Pair Y) (Q : UnipotentSeries.Pair Z) : Q.C → P.B → ℂ := by
  subst B
  exact I.restrictedMatrix P.P Q

namespace OrbitalLevis

attribute [local instance] OrbitalLevis.enumerate leviIntervals leviInitials

variable {L : OrbitalLevis A} [PartialOrder L.Index] (Y : L.Level S)
    (P : ∀ M, UnipotentSeries.Pair (Y.atLevi M))

/-- Data at strict inclusions. For a proper Levi inside the ambient
group both the induction and the added-place weights are already given. -/
structure IntervalIntegrals where
  t : ∀ i, (Y.sub i).P.tests
  inside : ∀ i j : L.Index, i < j → LeviInduction (L.levi j).M
  source : ∀ i j h, (inside i j h).M = (L.levi i).M
  localWeight : ∀ i j : L.Index, i < j → (L.levi i).M.Z.unramifiedClasses (L.levi i).M.V S → ℂ
  old : ∀ H M, M < H → (P M).B → (L.groupAt H).T.space → ℂ
  large : ∀ H M, M < H → (P M).C → (Y.atLevi H).T.space → ℂ

namespace IntervalIntegrals

variable {Y P} (D : IntervalIntegrals Y P)

/-- Matrix on a strict inclusion, using the case equality in the interior. -/
def strictMatrix : ∀ M K, M < K → (P M).C → (P K).B → ℂ :=
  WithTop.recTopCoe (fun _ h => (not_top_lt h).elim) fun i =>
    WithTop.recTopCoe (fun _ => (L.levi i).restrictedMatrix (P ⊤).P (P ↑i)) fun j h =>
      (D.inside i j (WithTop.coe_lt_coe.mp h)).restrictedAt (D.source i j _) (P ↑j) (P ↑i)

def strictWeight : ∀ M K, M < K → (L.groupAt M).Z.unramifiedClasses (L.groupAt M).V S → ℂ :=
  WithTop.recTopCoe (fun _ h => (not_top_lt h).elim) fun i =>
    WithTop.recTopCoe (fun _ => Y.r i) fun j h => D.localWeight i j (WithTop.coe_lt_coe.mp h)

def matrix (M K : WithTop L.Index) (y : (P M).C) (x : (P K).B) : ℂ :=
  if h : K = M then (P M).R.ind (P M).z y (h ▸ x)
  else if e : M < K then D.strictMatrix M K e y x else 0

def unit (M K : WithTop L.Index) : (P M).C → ℂ :=
  if K = M then (P M).R.unit (P M).z (Y.testAt D.t M)
  else if e : M < K then (P M).R.weighted (P M).z (D.strictWeight M K e) else 0

/-- At equal indices use the measured orbital integral itself. -/
def J (H M : WithTop L.Index) (x : (P M).B) (f : (L.groupAt H).T.space) : ℂ :=
  if h : H = M then OrbitalLift.value ((P M).P.P.measure x) (h ▸ f)
  else if e : M < H then D.old H M e x f else 0

/-- In the enlarged integral use the tensor of the original test with
the unit at the additional places. -/
def largeJ (H M : WithTop L.Index) (y : (P M).C) (f : (L.groupAt H).T.space) : ℂ :=
  let g := (Y.atLevi H).P.tensor f (Y.testAt D.t H)
  if h : H = M then OrbitalLift.value ((P M).Q.P.measure y) (h ▸ g)
  else if e : M < H then D.large H M e y g else 0

theorem diagonal (M : WithTop L.Index) :
    D.unit M M = (P M).R.unit (P M).z (Y.testAt D.t M) := ite_eq_left rfl

theorem weighted (i : L.Index) :
    D.unit ↑i ⊤ = (P ↑i).R.weighted (P ↑i).z (Y.r i) := by
  rw [unit, ite_eq_right (WithTop.coe_lt_top i).ne', dite_eq_left (WithTop.coe_lt_top i)]
  rfl

theorem restrict (M : WithTop L.Index) : D.matrix M M = (P M).R.ind (P M).z := by
  funext y x
  rw [matrix, dite_eq_left rfl]

theorem transitive (i : L.Index) (y : (P ↑i).C) (x : (P ⊤).B) :
    D.matrix ↑i ⊤ y x = ∑ b, D.matrix ↑i ↑i y b * (L.levi i).seriesMatrix (P ⊤).P (P ↑i).P b x := by
  rw [D.restrict, matrix, dite_eq_right (WithTop.coe_lt_top i).ne', dite_eq_left (WithTop.coe_lt_top i)]
  exact (L.levi i).restrictedMatrix_eq (P ⊤).P (P ↑i) y x

theorem diagonal_split (H : WithTop L.Index) (y : (P H).C) (f : (L.groupAt H).T.space) :
    D.largeJ H H y f = ∑ K ∈ Icc H H, D.unit H K y * ∑ x, D.matrix H K y x * D.J H K x f := by
  rw [Icc_self, sum_singleton, D.diagonal, D.restrict]
  simp only [largeJ, J]
  exact ((P H).R.tensor (P H).z (Y.testAt D.t H) y f).symm

/-- The independent ordinary expansion and splitting inputs at the two
sets. Splitting is required only at strict inclusions. -/
structure Laws (W : L.WeylOrders) : Prop where
  nonzero : ∀ i y, (Y.sub i).P.orbital ((P ↑i).R.added y) (D.t i) ≠ 0
  expansions : ∀ H f,
    (∑ M ∈ Iic H, W.orderAt M / W.orderAt H * ∑ x, (P M).P.a x * D.J H M x f) =
     ∑ M ∈ Iic H, W.orderAt M / W.orderAt H * ∑ y, (P M).Q.a y * D.largeJ H M y f
  splitting : ∀ H M, M < H → ∀ y f, D.largeJ H M y f =
    ∑ K ∈ Icc M H, D.unit M K y * ∑ x, D.matrix M K y x * D.J H K x f

/-- Assemble the ordinary expansion with the induction row computed from
the measured rational representatives. -/
def ordinary {W : L.WeylOrders} (h : D.Laws W) (hb : UnipotentBoundedStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hs : ∀ i, (L.levi i).SemisimpleSupport)
    (N : ∀ i b, (L.levi i).RadicalMeasure (P ↑i).P.P b) : OrdinaryIntegrals W Y where
  series := P
  t := D.t
  nonzero := h.nonzero
  Test H := (L.groupAt H).T.space
  J := D.J
  J' := D.largeJ
  unit := D.unit
  ind := D.matrix
  diagonal := D.diagonal
  weighted := D.weighted
  restrict := D.restrict
  induce i := (L.levi i).seriesMatrix (P ⊤).P (P ↑i).P
  transitive := D.transitive
  term i f g hg := (L.levi i).seriesMatrix_apply (P ⊤).P (P ↑i).P hb hm (hs i) (N i) f g hg
  lift M f := ⟨f, fun x => by rw [J, dite_eq_left rfl]⟩
  expansions := h.expansions
  splitting H M le := by
    rcases le.eq_or_lt with rfl | lt
    · exact D.diagonal_split _
    · exact h.splitting H M lt

end IntervalIntegrals
end OrbitalLevis
end Langlands.Stabilization.Geometric
