import Langlands.GroupScheme.Chevalley.MiddleExteriorDescent
import Langlands.Algebra.UnitaryDiscriminant.SplitCenter
import Langlands.Algebra.NumberFieldBrauerProfileDegree
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Matrix size of a unitary algebra with trivial discriminant class -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

universe u

namespace Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle

open Langlands.Brauer Langlands.CentralSimple Langlands.CentralDivision NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  {F : IntermediateField K L} [Algebra.IsQuadraticExtension K F] {m : ℕ}
  (c : Cocycle F (Fin (2 * (m + 1))))

/-- The central simple algebra over the quadratic center given by the chart. -/
abbrev unitaryCSA : CSA.{u, u} F where
  toAlgCat := AlgCat.of F c.Alg

/-- The discriminant class restricted to the quadratic center is the half-degree
multiple of the Brauer class of the unitary algebra. -/
theorem scalarExtension_chartDiscriminantClass :
    scalarExtension F c.chartDiscriminantClass = (m + 1) • classOf c.unitaryCSA :=
  UnitaryDiscriminant.scalarExtension_discriminantClass (m := m + 1) (A := c.unitaryCSA)
    c.restrictNormal_ne_one c.isUnitary c.action.descentEquiv

/-- Over a totally complex number field, vanishing of the chart discriminant
forces the matrix size over the coefficient division algebra to be even. -/
theorem even_matrixSize_of_chartDiscriminantClass_eq_zero [NumberField K] [IsTotallyComplex K]
    {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    {r : ℕ} [NeZero r] (e : c.Alg ≃ₐ[F] Matrix (Fin r) (Fin r) D)
    (hzero : c.chartDiscriminantClass = 0) : Even r := by
  let : NumberField F := NumberField.of_module_finite K F
  let : IsTotallyComplex F := isTotallyComplex_of_algebra K F
  let : Algebra.IsCentral F D := isCentral_of_algEquiv_matrix e
  let A := divisionAlgebraCSA F D
  let d := reducedDegree F D
  have hc : classOf c.unitaryCSA = classOf A :=
    (classOf_eq_of_algEquiv (B := matrix A r) e).trans (classOf_matrix A r)
  have h := c.scalarExtension_chartDiscriminantClass
  rw [hzero, map_zero, hc] at h
  have ho : d ∣ m + 1 := by
    change reducedDegree F D ∣ m + 1
    rw [← numberFieldTotallyComplexBrauerPeriodIndex F D]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.symm
  have hdim := e.toLinearEquiv.finrank_eq
  rw [c.finrank_alg, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin,
    finrank_eq_reducedDegree_mul_self F D] at hdim
  have hsquare : (2 * (m + 1)) * (2 * (m + 1)) = (r * d) * (r * d) := by
    simpa only [d, mul_mul_mul_comm] using hdim
  have hsize : 2 * (m + 1) = r * d := by
    simpa only [Nat.sqrt_eq] using congrArg Nat.sqrt hsquare
  obtain ⟨s, hs⟩ := ho
  refine ⟨s, Nat.eq_of_mul_eq_mul_right (reducedDegree_pos F D) ?_⟩
  calc
    r * d = 2 * (m + 1) := hsize.symm
    _ = (s + s) * d := by rw [hs]; ring

end Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle
