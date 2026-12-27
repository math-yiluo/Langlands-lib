import Langlands.Endoscopy.GeometricTransfer.KWeilDual
import Mathlib.Algebra.Group.Int.TypeTags

/-! # Contraction in the character lattice of a dual torus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase

variable {V W M N : Type} [CommGroup V] [CommGroup M] [CommGroup N]

/-- Power of a fixed element, as a homomorphism from the integers. -/
def zPower (v : V) : Multiplicative ℤ →* V :=
  MonoidHom.mk' (fun n => v ^ n.toAdd) (fun _ _ => zpow_add _ _ _)

namespace Contraction
variable (M) [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

abbrev Index := Module.Free.ChooseBasisIndex ℤ (Additive M)

def vector (i : Index M) : M := (Module.Free.chooseBasis ℤ (Additive M) i).toMul

def coord (i : Index M) : ZForm M :=
  MonoidHom.mk' (fun m => Multiplicative.ofAdd
    ((Module.Free.chooseBasis ℤ (Additive M)).repr (Additive.ofMul m) i)) (by
      intro m n
      simp only [ofMul_mul, map_add, Finsupp.add_apply, ofAdd_add])

variable {M}

theorem expand (v : M →* V) :
    (∏ i : Index M, (zPower (v (vector M i))).comp (coord M i)) = v := by
  apply MonoidHom.ext
  intro m
  rw [MonoidHom.finsetProd_apply]
  change (∏ i : Index M, v (vector M i) ^ (coord M i m).toAdd) = v m
  simp only [← map_zpow, ← map_prod]
  apply congrArg v
  have e := (Module.Free.chooseBasis ℤ (Additive M)).sum_repr (Additive.ofMul m)
  have h := congrArg Additive.toMul e
  rw [toMul_sum] at h
  exact h

theorem expand_form (q : ZForm M) : (∏ i : Index M,
    (coord M i) ^ (q (vector M i)).toAdd) = q := by
  refine Eq.trans ?_ (expand q)
  apply Finset.prod_congr rfl
  intro i _
  apply MonoidHom.ext
  intro m
  change coord M i m ^ (q (vector M i)).toAdd = q (vector M i) ^ (coord M i m).toAdd
  apply Multiplicative.toAdd.injective
  rw [Int.toAdd_zpow, Int.toAdd_zpow, mul_comm]

end Contraction
open Contraction

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

/-- Evaluate the two factors on a basis and its integral dual. -/
def contract (c : V →* ComplexDual M) : (M →* V) →* ℂˣ :=
  MonoidHom.mk' (fun v => ∏ i : Index M, c (v (vector M i)) (coord M i)) (by
    intro a b
    simp only [MonoidHom.mul_apply, map_mul, Finset.prod_mul_distrib])

theorem contract_power (c : V →* ComplexDual M) (v : V) (q : ZForm M) :
    contract c ((zPower v).comp q) = c v q := by
  change (∏ i : Index M, c (v ^ (q (vector M i)).toAdd) (coord M i)) = _
  simp only [map_zpow, MonoidHom.zpow_apply]
  calc
    _ = c v (∏ i : Index M, coord M i ^ (q (vector M i)).toAdd) := by
      rw [map_prod]; simp only [map_zpow]
    _ = _ := by rw [expand_form]

theorem contract_unique (c : V →* ComplexDual M) (F : (M →* V) →* ℂˣ)
    (h : ∀ (v : V) (q : ZForm M), F ((zPower v).comp q) = c v q) : F = contract c := by
  apply MonoidHom.ext
  intro v
  rw [← expand v, map_prod, map_prod]
  exact Finset.prod_congr rfl fun _ _ => (h _ _).trans (contract_power c _ _).symm

theorem contract_mul (c d : V →* ComplexDual M) (v : M →* V) :
    contract (c * d) v = contract c v * contract d v := by
  simp only [contract, MonoidHom.mk'_apply, MonoidHom.mul_apply, Finset.prod_mul_distrib]

theorem contract_one (v : M →* V) : contract (1 : V →* ComplexDual M) v = 1 := by
  simp [contract]

theorem contract_comp [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
    (p : M →* N) (c : V →* ComplexDual M) (v : N →* V) :
    contract c (v.comp p) = contract ((dualMap p).comp c) v := by
  let r : (N →* V) →* (M →* V) := MonoidHom.mk' (fun a => a.comp p) (fun _ _ => rfl)
  change contract c (r v) = _
  rw [← expand v, map_prod r, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change contract c ((zPower (v (vector N i))).comp ((coord N i).comp p)) = _
  rw [contract_power, contract_power]
  rfl

end Langlands.Endoscopy.GeometricTransfer.RealPhase
