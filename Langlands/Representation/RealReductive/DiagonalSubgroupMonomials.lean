import Langlands.Representation.RealReductive.DualTorusLattice
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Monomial relations of diagonal complex subgroups -/

set_option autoImplicit false

noncomputable section

open Multiplicative

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι]

/-- The lattice of integral exponents whose monomial character is trivial on a
subgroup of a product of complex unit groups. -/
def diagonalRelations (H : Subgroup (ι → ℂˣ)) : Submodule ℤ (ι → ℤ) where
  carrier := {a | ∀ z ∈ H, dualTorusEvaluation z (ofAdd a) = 1}
  zero_mem' z _ := (dualTorusEvaluation z).map_one
  add_mem' ha hb z hz := by
    change dualTorusEvaluation z (ofAdd _ * ofAdd _) = 1
    rw [map_mul, ha z hz, hb z hz, one_mul]
  smul_mem' n a ha z hz := by
    change dualTorusEvaluation z (ofAdd (n • a)) = 1
    rw [ofAdd_zsmul, map_zpow, ha z hz, one_zpow]

private def monomialValue (z : ι → ℂˣ) (a : ι →₀ ℕ) : ℂ :=
  ∏ i, (z i : ℂ) ^ a i

private def restrictedMonomial (H : Subgroup (ι → ℂˣ)) (a : ι →₀ ℕ) : H →* ℂ where
  toFun z := monomialValue z a
  map_one' := by simp [monomialValue]
  map_mul' x y := by simp [monomialValue, mul_pow, Finset.prod_mul_distrib]

private theorem coe_dualTorusEvaluation_nat (z : ι → ℂˣ) (a : ι →₀ ℕ) :
    (dualTorusEvaluation z (ofAdd (fun i => (a i : ℤ))) : ℂ) = monomialValue z a := by
  change Units.coeHom ℂ (∏ i, z i ^ (a i : ℤ)) = _
  simp [monomialValue, map_prod]

private theorem monomialValue_eq_of_restrictedMonomial_eq
    {H : Subgroup (ι → ℂˣ)} {z : ι → ℂˣ}
    (hz : ∀ a ∈ diagonalRelations H, dualTorusEvaluation z (ofAdd a) = 1)
    {a b : ι →₀ ℕ} (h : restrictedMonomial H a = restrictedMonomial H b) :
    monomialValue z a = monomialValue z b := by
  let a' : ι → ℤ := fun i => a i
  let b' : ι → ℤ := fun i => b i
  have hab : a' - b' ∈ diagonalRelations H := by
    intro x hx
    change dualTorusEvaluation x (ofAdd a' / ofAdd b') = 1
    rw [map_div, div_eq_one]
    apply Units.val_injective
    rw [coe_dualTorusEvaluation_nat, coe_dualTorusEvaluation_nat]
    exact DFunLike.congr_fun h ⟨x, hx⟩
  have hm := hz (a' - b') hab
  change dualTorusEvaluation z (ofAdd a' / ofAdd b') = 1 at hm
  rw [map_div, div_eq_one] at hm
  simpa only [a', b', coe_dualTorusEvaluation_nat] using congrArg (fun u : ℂˣ => (u : ℂ)) hm

/-- A point that kills the integral monomial relations of a diagonal subgroup
also kills every polynomial that vanishes on the subgroup. -/
theorem eval_eq_zero_of_diagonalRelations
    {H : Subgroup (ι → ℂˣ)} {z : ι → ℂˣ}
    (hz : ∀ a ∈ diagonalRelations H, dualTorusEvaluation z (ofAdd a) = 1)
    (p : MvPolynomial ι ℂ) (hp : ∀ x ∈ H, MvPolynomial.eval (fun i => (x i : ℂ)) p = 0) :
    MvPolynomial.eval (fun i => (z i : ℂ)) p = 0 := by
  classical
  let χ := restrictedMonomial H
  let characters := p.support.image χ
  let coeffSum (c : H →* ℂ) := ∑ a ∈ p.support.filter (fun a => χ a = c), p.coeff a
  have mapsTo a (ha : a ∈ p.support) : χ a ∈ characters := Finset.mem_image_of_mem χ ha
  have hsum : ∑ c ∈ characters, coeffSum c • (c : H → ℂ) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeffSum,
      Finset.sum_mul]
    calc
      _ = ∑ a ∈ p.support, p.coeff a * χ a x := by
        rw [← Finset.sum_fiberwise_of_maps_to mapsTo (fun a => p.coeff a * χ a x)]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
      _ = 0 := by
        simpa only [MvPolynomial.eval_eq', χ, restrictedMonomial, MonoidHom.coe_mk,
          OneHom.coe_mk, monomialValue] using hp x x.property
  have hcoeff : ∀ c ∈ characters, coeffSum c = 0 :=
    (linearIndependent_iff'.mp (linearIndependent_monoidHom H ℂ)) characters coeffSum hsum
  rw [MvPolynomial.eval_eq']
  change (∑ a ∈ p.support, p.coeff a * monomialValue z a) = 0
  rw [← Finset.sum_fiberwise_of_maps_to mapsTo (fun a => p.coeff a * monomialValue z a)]
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hc
  calc
    (∑ a ∈ p.support.filter (fun a => χ a = c), p.coeff a * monomialValue z a) =
        ∑ a ∈ p.support.filter (fun a => χ a = c), p.coeff a * monomialValue z b := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [monomialValue_eq_of_restrictedMonomial_eq hz ((Finset.mem_filter.mp ha).2.trans hb.symm)]
    _ = coeffSum c * monomialValue z b := (Finset.sum_mul ..).symm
    _ = 0 := by rw [hcoeff c hc, zero_mul]

/-- A polynomially defined diagonal subgroup is recovered as the annihilator
of its lattice of monomial relations. -/
theorem mem_iff_diagonalRelations {H : Subgroup (ι → ℂˣ)}
    (hH : ∀ z : ι → ℂˣ, (∀ p : MvPolynomial ι ℂ,
      (∀ x ∈ H, MvPolynomial.eval (fun i => (x i : ℂ)) p = 0) →
        MvPolynomial.eval (fun i => (z i : ℂ)) p = 0) → z ∈ H)
    (z : ι → ℂˣ) :
    z ∈ H ↔ ∀ a ∈ diagonalRelations H, dualTorusEvaluation z (ofAdd a) = 1 :=
  ⟨fun hz _ ha => ha z hz, fun hz => hH z fun p hp => eval_eq_zero_of_diagonalRelations hz p hp⟩

end Langlands.RealReductive
