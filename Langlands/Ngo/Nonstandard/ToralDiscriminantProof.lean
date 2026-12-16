import Langlands.Ngo.Nonstandard.ToralComparison
import Langlands.Ngo.Nonstandard.RootScalingProof
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # The unit relating the two signed root products -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

variable {A B : BasedDatum} {ψ : Isogeny A B} {R : Type*} [CommRing R]

private theorem toralLinear_nsmul {X : Type*} [AddCommGroup X] (n : ℕ) (x : X) :
    toralLinear R (n • x) = (n : R) • toralLinear R x := by
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul ((SymmetricAlgebra.ι R _).toAddMonoidHom.comp
    (TensorProduct.mk ℤ R X 1).toAddMonoidHom) n x

private theorem unit_of_dvd_twice {d m : ℕ} (h : d ∣ 2 * m)
    (htwo : IsUnit (2 : R)) (hm : IsUnit (m : R)) : IsUnit (d : R) := by
  apply isUnit_of_dvd_unit (Nat.cast_dvd_cast h)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact htwo.mul hm

private theorem rootLinear_unit {i : A.I} {j : B.I} {q : ℚ}
    (hq : ScalesRoot ψ i j q) (hb : RootScaleBounds ψ i j q)
    (htwo : IsUnit (2 : R)) (h₁ : IsUnit (firstIndex ψ : R)) (h₂ : IsUnit (secondIndex ψ : R))
    {t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X} (ht : IdentifiesLinear ψ t) :
    ∃ s : Rˣ, t (toralLinear R (B.datum.root j)) = (s : R) • toralLinear R (A.datum.root i) := by
  have hden : q.den ∣ 2 * secondIndex ψ := by
    apply hb.1
    have hx : ψ.pull (ratMap B.X (B.datum.root j)) ∈ secondLattice ψ := ⟨_, rfl⟩
    obtain ⟨x, hx'⟩ := (firstLattice A).nsmul_relIndex_mem hx
    exact ⟨x, hx'.symm⟩
  have hnum : q.num.natAbs ∣ 2 * firstIndex ψ := by
    apply hb.2
    have hy : ratMap A.X (A.datum.root i) ∈ firstLattice A := ⟨_, rfl⟩
    obtain ⟨y, hy'⟩ := (secondLattice ψ).nsmul_relIndex_mem hy
    refine ⟨y, ψ.pull.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact hy'.symm
  have hcast : (q.num : ℚ) = q.num.natAbs := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.1.le)]
  have hxy : ψ.pull (ratMap B.X (q.den • B.datum.root j)) =
      ratMap A.X (q.num.natAbs • A.datum.root i) := by
    rw [map_nsmul, map_nsmul, map_nsmul, hq.2, ← Nat.cast_smul_eq_nsmul ℚ,
      ← mul_smul, Rat.den_mul_eq_num, hcast, Nat.cast_smul_eq_nsmul]
  obtain ⟨b, hb'⟩ := unit_of_dvd_twice hden htwo h₂
  obtain ⟨a, ha⟩ := unit_of_dvd_twice hnum htwo h₁
  refine ⟨b⁻¹ * a, b.isUnit.smul_left_cancel.mp ?_⟩
  rw [Units.val_mul, ← mul_smul, ← mul_assoc, Units.mul_inv, one_mul, ha, hb',
    ← map_smul, ← toralLinear_nsmul, ht _ _ hxy, toralLinear_nsmul]

/-- Under the comparison on integral characters, the two discriminants agree
up to a unit of the base ring when two and both lattice indices are invertible. -/
theorem toralDiscriminant (ψ : Isogeny A B) (R : Type*) [CommRing R] :
    ToralDiscriminantStatement ψ R := by
  intro htwo h₁ h₂ t c ht hc
  obtain ⟨σ, q, hq⟩ := rootScaling ψ
  choose s hs using fun j => rootLinear_unit (hq j).1 (hq j).2 htwo h₁ h₂ ht
  let := Fintype.ofFinite A.I
  let := Fintype.ofFinite B.I
  refine ⟨∏ j, s j, Subtype.ext ?_⟩
  rw [hc, Subalgebra.coe_smul, rootDiscriminant_val, rootDiscriminant_val, map_prod]
  simp only [hs, Finset.prod_smul, Units.coe_prod]
  rw [Equiv.prod_comp σ (fun i => toralLinear R (A.datum.root i))]

end Langlands.Ngo.Nonstandard
