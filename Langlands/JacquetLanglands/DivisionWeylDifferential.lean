import Langlands.Algebra.RegularTrace
import Langlands.JacquetLanglands.MatchingCentralizers
import Langlands.JacquetLanglands.MatchingDiscriminant

/-! # The Weyl differential of a division unit -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (adjointDefect finrank_ker_adjointDefect mem_ker_adjointDefect_iff
  det_projection_sub_of_isCompl)
open Langlands.CentralSimple
open Module

universe u

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]

/-- The kernel of the adjoint defect is the centralizer algebra. -/
theorem ker_unitAdjointDefect_eq (g : Dˣ) :
    (unitAdjointDefect F g).ker = (Subalgebra.centralizer F {g.val}).toSubmodule := by
  ext x
  simp only [LinearMap.mem_ker, unitAdjointDefect_apply, sub_eq_zero,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hx
    have he := congrArg (· * g.val) hx
    simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] using he
  · intro hx
    rw [hx, mul_assoc x, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

variable [FiniteDimensional F D] [CharZero F]

/-- The image of the adjoint defect is a complement to the centralizer. -/
theorem isCompl_ker_range_unitAdjointDefect (g : Dˣ) :
    IsCompl (unitAdjointDefect F g).ker (unitAdjointDefect F g).range := by
  let d := unitAdjointDefect F g
  have htrace (a : D) : Langlands.Algebra.regularTrace F D (d a) = 0 := by
    change Langlands.Algebra.regularTrace F D (unitAdjointDefect F g a) = 0
    rw [unitAdjointDefect_apply, map_sub, Langlands.Algebra.regularTrace_mul_comm F D
      (g.val * a) g⁻¹.val, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul, sub_self]
  have hd : Disjoint d.ker d.range := by
    rw [disjoint_iff_inf_le]
    rintro _ ⟨hyker, x, rfl⟩
    change d x ∈ (⊥ : Submodule F D)
    rw [Submodule.mem_bot]
    by_contra hne
    have hy : Commute (d x) g.val := by
      have hm : d x ∈ (Subalgebra.centralizer F {g.val}).toSubmodule :=
        ker_unitAdjointDefect_eq (F := F) g ▸ hyker
      exact ((Subalgebra.mem_centralizer_iff F).mp hm g.val (Set.mem_singleton _)).symm
    have hcalc : d ((d x)⁻¹ * x) = 1 := by
      change unitAdjointDefect F g ((d x)⁻¹ * x) = 1
      rw [unitAdjointDefect_apply, ← mul_assoc g.val (d x)⁻¹ x, ← hy.inv_left₀.eq,
        mul_assoc (d x)⁻¹ g.val x, mul_assoc (d x)⁻¹ (g.val * x), ← mul_sub,
        ← unitAdjointDefect_apply F]
      exact inv_mul_cancel₀ hne
    have hz := htrace ((d x)⁻¹ * x)
    rw [hcalc, Langlands.Algebra.regularTrace_one] at hz
    exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F) (M := D)).ne') hz
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq d.ker d.range
  rw [hd.eq_bot, finrank_bot, add_zero, add_comm (finrank F d.ker),
    d.finrank_range_add_finrank_ker] at hdim
  exact ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_iff_finrank_eq.mpr hdim)⟩

/-- The Weyl differential in ambient coordinates has the identity on the
centralizer and the negative adjoint defect on its transverse complement. -/
def divisionWeylDifferential (g : Dˣ) : Module.End F D :=
  let d := unitAdjointDefect F g
  d.ker.projection d.range (isCompl_ker_range_unitAdjointDefect g) - d

variable [Algebra.IsCentral F D]

/-- The centralizer of a regular division unit has dimension the reduced degree. -/
theorem finrank_ker_unitAdjointDefect (g' : Dˣ) (hg' : IsRegular F D g') :
    finrank F (unitAdjointDefect F g').ker = reducedDegree F D := by
  obtain ⟨g, h⟩ := exists_corresponds F D g' hg'
  let C := Subalgebra.centralizer F {g.val}
  let C' := Subalgebra.centralizer F {g'.val}
  have hC : C.toSubmodule = (adjointDefect g).ker := by
    ext x
    simp only [C, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq, mem_ker_adjointDefect_iff, commute_iff_eq, eq_comm]
  rw [ker_unitAdjointDefect_eq g', C'.toSubmoduleEquiv.finrank_eq,
    ← h.centralizerAlgebraEquiv.toLinearEquiv.finrank_eq,
    ← C.toSubmoduleEquiv.finrank_eq, hC, finrank_ker_adjointDefect g h.1.1]

/-- At a regular division unit the ambient differential is invertible and
its determinant is the division Weyl discriminant. -/
theorem det_divisionWeylDifferential (g : Dˣ) (hg : IsRegular F D g) :
    IsUnit (divisionWeylDifferential (F := F) g).det ∧
      (divisionWeylDifferential (F := F) g).det = divisionWeylDiscriminant (F := F) g := by
  have h := det_projection_sub_of_isCompl (unitAdjointDefect F g)
    (isCompl_ker_range_unitAdjointDefect g)
  rw [finrank_ker_unitAdjointDefect g hg] at h
  exact h

end Langlands.JacquetLanglands
