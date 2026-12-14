import Langlands.Shimura.PEL.HarrisKottwitzTraceOne
import Mathlib.RingTheory.Nakayama

/-! # Constructing trace-one elements in mixed characteristic -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A central element separated from its conjugate by an integral unit. -/
structure CentralSeparator (O : Subalgebra R A) (σ : AlgebraInvolution R A) where
  a : A
  mem : a ∈ O
  central (x : A) : Commute a x
  diff : Aˣ
  diff_eq : (diff : A) = a - σ a
  diff_mem : (diff : A) ∈ O
  inv_mem : (↑diff⁻¹ : A) ∈ O

namespace CentralSeparator

variable {O : Subalgebra R A} {σ : AlgebraInvolution R A} (C : CentralSeparator O σ)

theorem diff_central (x : A) : Commute (C.diff : A) x := by
  have h : Commute (σ C.a) x := by
    have e := congrArg σ.linear (C.central (σ x)).eq
    rw [σ.apply_mul, σ.apply_mul, σ.apply_apply] at e
    exact e.symm
  rw [C.diff_eq]
  exact (C.central x).sub_left h

theorem diff_skew : σ (C.diff : A) = - (C.diff : A) := by
  rw [C.diff_eq, map_sub, σ.apply_apply, neg_sub]

theorem inv_skew : σ (↑C.diff⁻¹ : A) = - (↑C.diff⁻¹ : A) := by
  have h : σ.units C.diff = - C.diff := Units.ext C.diff_skew
  rw [← σ.units_val, σ.units_inv, h]
  rfl

/-- When two is invertible use half of one plus the skew unit. -/
def ofTwoUnit (h : IsUnit (2 : R)) : CentralTraceOne O σ where
  t := (↑h.unit⁻¹ : R) • (1 + (C.diff : A))
  mem := O.smul_mem (O.add_mem O.one_mem C.diff_mem) _
  central x := ((Commute.one_left _).add_left (C.diff_central x)).smul_left _
  trace := by
    rw [σ.apply_smul, σ.apply_add, σ.apply_one, C.diff_skew, ← smul_add,
      show (1 : A) + C.diff + (1 + -(C.diff : A)) = (2 : R) • (1 : A) by rw [two_smul]; abel,
      smul_smul, show (↑h.unit⁻¹ : R) * 2 = 1 from h.unit.inv_mul, one_smul]
  diff := C.diff
  diff_eq := by
    rw [σ.apply_smul, σ.apply_add, σ.apply_one, C.diff_skew, ← smul_sub,
      show (1 : A) + C.diff - (1 + -(C.diff : A)) = (2 : R) • (C.diff : A) by rw [two_smul]; abel,
      smul_smul, show (↑h.unit⁻¹ : R) * 2 = 1 from h.unit.inv_mul, one_smul]
  inv_mem := C.inv_mem

open IsLocalRing

private theorem unit_two_mul_sub_one [IsLocalRing R] [Module.Finite R O]
    (h : ¬ IsUnit (2 : R)) (x : O) (hc : ∀ y : O, Commute x y) :
    IsUnit (2 * x - 1) := by
  let f := LinearMap.mulLeft R (2 * x - 1)
  have he : (⊤ : Submodule R O) ≤ LinearMap.range f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson (⊥ : Ideal R))
    intro y _
    refine Submodule.mem_sup.mpr ⟨f (-y), ⟨_,rfl⟩, (2 : R) • (x*y),
      Submodule.smul_mem_smul (show (2 : R) ∈ maximalIdeal R from h) (Submodule.mem_top : x*y ∈ (⊤ : Submodule R O)), ?_⟩
    change (2 * x - 1) * -y + _ = _
    rw [two_smul]
    noncomm_ring
  obtain ⟨y,hy⟩ := he (Submodule.mem_top (x := (1 : O)))
  change (2 * x - 1) * y = 1 at hy
  have c : Commute (2 * x - 1) y := ((Commute.ofNat_left _ _).mul_left (hc y)).sub_left (.one_left _)
  exact ⟨⟨_, y, hy, c.eq.symm.trans hy⟩, rfl⟩

/-- When two belongs to the maximal ideal, divide the separator by its skew difference. -/
def ofTwoNonunit [IsLocalRing R] [Module.Finite R O] (h : ¬ IsUnit (2 : R)) :
    CentralTraceOne O σ := by
  let t : O := ⟨C.a * (↑C.diff⁻¹ : A), O.mul_mem C.mem C.inv_mem⟩
  have hc (x : A) : Commute (t : A) x :=
    (C.central x).mul_left (C.diff_central x).units_inv_left
  have ht : (t : A) + σ (t : A) = 1 := by
    change C.a * (↑C.diff⁻¹ : A) + σ (C.a * (↑C.diff⁻¹ : A)) = 1
    rw [σ.apply_mul, C.inv_skew, neg_mul, (C.diff_central (σ C.a)).units_inv_left.eq,
      ← sub_eq_add_neg, ← sub_mul, ← C.diff_eq, C.diff.mul_inv]
  have hu := unit_two_mul_sub_one h t (fun y => Subtype.ext (hc y).eq)
  refine ⟨t,t.prop,hc,ht,Units.map O.val.toMonoidHom hu.unit,?_,?_⟩
  · change O.val (2 * t - 1) = _
    rw [map_sub, map_mul, map_ofNat, map_one, two_mul, eq_sub_of_add_eq' ht]
    change (t : A) + t - 1 = _
    abel
  · exact (↑hu.unit⁻¹ : O).prop

/-- A central separator gives a trace-one separator at every residue characteristic. -/
def traceOne [IsLocalRing R] [Module.Finite R O] : CentralTraceOne O σ := by
  classical
  exact if h : IsUnit (2 : R) then C.ofTwoUnit h else C.ofTwoNonunit h

end CentralSeparator
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
