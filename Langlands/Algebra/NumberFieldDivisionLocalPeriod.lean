import Langlands.Algebra.LocalReducedCharpolyNeighborhood
import Langlands.Algebra.NumberFieldBrauerProfileDegree
import Langlands.ClassFieldTheory.Local.LocalDivisionBrauerOrder
import Langlands.FieldTheory.ClosureTransport
import Langlands.Global.FiniteCompletionLocalField

/-! # Local periods and the degree of a division algebra -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.CentralDivision Langlands.CentralSimple Langlands.Global

universe u

namespace Langlands.Brauer

variable {F : Type u} [Field F] [NumberField F]

/-- The order of the class of `A` over the completion at the finite place `p`. -/
def finiteLocalBrauerPeriod (A : CSA.{u, u} F) (p : Langlands.Global.FinitePlace F) : ℕ :=
  addOrderOf (classOf (baseChange (FiniteCompletion F p) A))

/-- At a finite place, the local period is the reduced degree of the division factor. -/
theorem finiteLocalBrauerPeriod_eq_of_matrix (A : CSA.{u, u} F)
    (p : Langlands.Global.FinitePlace F) (D : Type u) [DivisionRing D]
    [Algebra (FiniteCompletion F p) D] [FiniteDimensional (FiniteCompletion F p) D]
    [Algebra.IsCentral (FiniteCompletion F p) D] {l : ℕ} [NeZero l]
    (e : baseChange (FiniteCompletion F p) A ≃ₐ[FiniteCompletion F p] Matrix (Fin l) (Fin l) D) :
    finiteLocalBrauerPeriod A p = reducedDegree (FiniteCompletion F p) D := by
  let K := FiniteCompletion F p
  let B := divisionAlgebraCSA K D
  let : ValuativeRel K := FiniteCompletion.valuativeRel p
  let : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField p
  have he := classOf_eq_of_algEquiv (B := matrix B l) e
  rw [finiteLocalBrauerPeriod, he, classOf_matrix]
  exact Langlands.ClassFieldTheory.Local.addOrderOf_localDivisionClass K D
    (finrank_eq_reducedDegree_mul_self K D)

variable [IsTotallyComplex F]

private theorem eq_zero_of_finite_scalarExtension_eq_zero (x : BrauerGroup.{u, u} F)
    (hx : ∀ p : Langlands.Global.FinitePlace F, scalarExtension (FiniteCompletion F p) x = 0) :
    x = 0 := by
  induction x using Quotient.inductionOn with
  | _ A =>
    change classOf A = 0
    apply (classOf_eq_zero_iff A).mpr
    apply numberFieldBrauerSplitting F A
    · intro p
      exact (classOf_eq_zero_iff _).mp (hx p)
    · intro w
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      let : IsAlgClosed w.Completion := Langlands.FieldTheory.isAlgClosed_of_ringEquiv _ e.symm
      exact isSplit_of_isAlgClosed (baseChange w.Completion A)

variable (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- The global reduced degree is the least common multiple of the finite local periods,
in the form of its divisibility property. -/
theorem division_reducedDegree_dvd_iff_finiteLocalBrauerPeriod_dvd (m : ℕ) :
    reducedDegree F D ∣ m ↔
      ∀ p : Langlands.Global.FinitePlace F, finiteLocalBrauerPeriod (divisionAlgebraCSA F D) p ∣ m := by
  rw [← numberFieldTotallyComplexBrauerPeriodIndex F D, addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro hm p
    rw [finiteLocalBrauerPeriod, addOrderOf_dvd_iff_nsmul_eq_zero, ← scalarExtension_classOf,
      ← map_nsmul, hm, map_zero]
  · intro hm
    apply eq_zero_of_finite_scalarExtension_eq_zero
    intro p
    rw [map_nsmul, scalarExtension_classOf]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hm p)

/-- Every positive proper block size fails the local divisibility condition at some
finite place. -/
theorem exists_finiteLocalBrauerPeriod_not_dvd {m : ℕ} (hm₀ : 0 < m) (hm : m < reducedDegree F D) :
    ∃ p : Langlands.Global.FinitePlace F, ¬ finiteLocalBrauerPeriod (divisionAlgebraCSA F D) p ∣ m := by
  by_contra! h
  have hdvd := (division_reducedDegree_dvd_iff_finiteLocalBrauerPeriod_dvd D m).mpr h
  exact (not_le_of_gt hm) (Nat.le_of_dvd hm₀ hdvd)

end Langlands.Brauer
