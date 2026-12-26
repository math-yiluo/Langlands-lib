import Langlands.Stabilization.Geometric.UnipotentComponentMeasures

/-! # Measured induction in the two unipotent series -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {B H : Type u}
    (I : LeviInduction A) (P : UnipotentSeries A.D B)

namespace LeviInduction

variable (Q : UnipotentSeries I.M.D H)

/-- Read ordinary induction on the orbital bases, converting the
source and target measures to those of the rational series. -/
def seriesMatrix (b : H) (x : B) : ℂ :=
  (Q.P.ratio b : ℂ) * I.resΓ (A.D.orbital (P.P.rep x).orbitalClass)
    (I.M.D.orbital (Q.P.rep b).orbitalClass) / (P.P.ratio x : ℂ)

variable [Fintype B]

/-- The component finiteness and ratios are obtained from the target
series. Only the induced measures are required for the individual lifts
in the Levi. -/
theorem seriesMatrix_iff (hb : UnipotentBoundedStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hs : I.SemisimpleSupport) (N : ∀ b, I.RadicalMeasure Q.P b) (a : H → B → ℂ) :
    (∀ f g, I.constantTerm f g → ∀ b, (∑ x, a b x * OrbitalLift.value (P.P.measure x) f) =
      OrbitalLift.value (Q.P.measure b) g) ↔ a = I.seriesMatrix P Q := by
  let : ∀ b, Fintype ↥(UnipotentIndices A.G A.V (I.targetIndex Q.P b)) :=
    fun b => P.componentFinite (I.targetIndex Q.P b)
  exact ((hm I Q.P hb (fun b => P.componentRatios (I.targetIndex Q.P b) hb) N).2 hs).2
    P.K P.good P.P P.labels P.tag a

theorem seriesMatrix_apply (hb : UnipotentBoundedStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hs : I.SemisimpleSupport) (N : ∀ b, I.RadicalMeasure Q.P b)
    (f : A.T.space) (g : I.M.T.space) (hg : I.constantTerm f g) (b : H) :
    (∑ x, I.seriesMatrix P Q b x * OrbitalLift.value (P.P.measure x) f) =
      OrbitalLift.value (Q.P.measure b) g :=
  (I.seriesMatrix_iff P Q hb hm hs N _).mpr rfl f g hg b

variable [DecidableEq (Place F)] {S : Finset (Place F)}
    {Y : I.M.Enlargement S} (U : UnipotentSeries.Pair Y)

/-- Induction of the restricted class with the measure from the large
set, assigning the scale `z` to the factor at the extra places. -/
def restrictedMatrix (y : U.C) (x : B) : ℂ :=
  (U.Q.P.ratio y : ℂ) * I.resΓ (A.D.orbital (P.P.rep x).orbitalClass)
    (I.M.D.orbital (U.P.P.rep (U.R.old y)).orbitalClass) /
    ((U.z y : ℂ) * (P.P.ratio x : ℂ))

omit [Fintype B] in
theorem restrictedMatrix_eq (y : U.C) (x : B) :
    I.restrictedMatrix P U y x = ∑ b, U.R.ind U.z y b * I.seriesMatrix P U.P b x := by
  rw [Finset.sum_eq_single (U.R.old y)]
  · rw [UnipotentSeries.Restriction.ind, ite_eq_left rfl, seriesMatrix, restrictedMatrix]
    field_simp
  · intro b _ h
    rw [UnipotentSeries.Restriction.ind, ite_eq_right h, zero_mul]
  · simp

omit [Fintype B] in
/-- The weighted row times the matrix is independent of the splitting
scale and of the normalization of the old Levi lift. -/
theorem weighted_matrix (r : I.M.Z.unramifiedClasses I.M.V S → ℂ) (y : U.C) (x : B) :
    U.R.weighted U.z r y * I.restrictedMatrix P U y x =
      r (U.R.added y) * (U.Q.P.ratio y : ℂ) *
        I.resΓ (A.D.orbital (P.P.rep x).orbitalClass)
          (I.M.D.orbital (U.P.P.rep (U.R.old y)).orbitalClass) / (P.P.ratio x : ℂ) := by
  rw [UnipotentSeries.Restriction.weighted, restrictedMatrix]
  field_simp

theorem restrictedMatrix_apply (hb : UnipotentBoundedStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hs : I.SemisimpleSupport) (N : ∀ b, I.RadicalMeasure U.P.P b)
    (f : A.T.space) (g : I.M.T.space) (hg : I.constantTerm f g) (y : U.C) :
    (∑ x, I.restrictedMatrix P U y x * OrbitalLift.value (P.P.measure x) f) =
      ∑ b, U.R.ind U.z y b * OrbitalLift.value (U.P.P.measure b) g := by
  simp only [restrictedMatrix_eq, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, I.seriesMatrix_apply P U.P hb hm hs N f g hg b]

theorem restrictedMatrix_tensor (hb : UnipotentBoundedStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hs : I.SemisimpleSupport) (N : ∀ b, I.RadicalMeasure U.P.P b)
    (f : A.T.space) (g : I.M.T.space) (hg : I.constantTerm f g) (t : Y.P.tests) (y : U.C) :
    U.R.unit U.z t y * (∑ x, I.restrictedMatrix P U y x * OrbitalLift.value (P.P.measure x) f) =
      OrbitalLift.value (U.Q.P.measure y) (Y.P.tensor g t) := by
  rw [I.restrictedMatrix_apply P U hb hm hs N f g hg y, U.R.tensor]

end LeviInduction
end Langlands.Stabilization.Geometric
