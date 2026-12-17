import Langlands.Endoscopy.Real.RealEllipticClifford
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Module

/-! # Commuting Clifford lifts of plane scalings -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal CliffordAlgebra

abbrev Cl (m : ℕ) := CliffordAlgebra (quad m)

variable {m : ℕ}

def gen (k : Index m) : Cl m := ι (quad m) (Pi.single k 1)

theorem anticommutator (j k : Index m) :
    gen j * gen k + gen k * gen j = if j.swap = k then 1 else 0 := by
  unfold gen
  rw [ι_mul_ι_add_swap,← QuadraticMap.polarBilin_apply_apply,polar_single]
  simp [Pi.single_apply,apply_ite]

theorem square_zero (k : Index m) : gen k * gen k = 0 := by
  unfold gen
  rw [ι_sq_scalar,quad_apply]
  cases k <;> simp [Pi.single_apply]

/-- The idempotent given by the ordered isotropic pair on one plane. -/
def plane (i : Half m) : Cl m := gen (.inl i) * gen (.inr i)

theorem reverse_plane (i : Half m) : reverse (plane i) = 1 - plane i := by
  have h := anticommutator (.inr i) (.inl i)
  simp only [Sum.swap_inr,↓reduceIte] at h
  unfold plane gen
  rw [reverse.map_mul,reverse_ι,reverse_ι]
  exact eq_sub_of_add_eq h

theorem left_plane (i : Half m) : gen (.inl i) * plane i = 0 := by
  rw [plane,← mul_assoc,square_zero,zero_mul]

theorem plane_right (i : Half m) : plane i * gen (.inr i) = 0 := by
  rw [plane,mul_assoc,square_zero,mul_zero]

theorem switched (i : Half m) : gen (.inr i) * gen (.inl i) = 1 - plane i := by
  apply eq_sub_of_add_eq
  exact (anticommutator _ _).trans (ite_eq_left rfl)

theorem plane_left (i : Half m) : plane i * gen (.inl i) = gen (.inl i) := by
  rw [plane,mul_assoc,switched,mul_sub,mul_one,left_plane,sub_zero]

theorem right_plane (i : Half m) : gen (.inr i) * plane i = gen (.inr i) := by
  rw [plane,← mul_assoc,switched,sub_mul,one_mul,plane_right,sub_zero]

theorem plane_sq (i : Half m) : plane i * plane i = plane i := by
  change plane i * (gen (.inl i) * gen (.inr i)) = _
  rw [← mul_assoc,plane_left]; rfl

theorem anti {j k : Index m} (h : j.swap ≠ k) : gen j * gen k = -(gen k * gen j) := by
  have e := anticommutator j k
  rw [ite_eq_right h] at e
  exact eq_neg_of_add_eq_zero_left e

theorem plane_gen {i : Half m} {k : Index m} (hl : (.inl i : Index m) ≠ k)
    (hr : (.inr i : Index m) ≠ k) : Commute (plane i) (gen k) := by
  change gen (.inl i) * gen (.inr i) * gen k = gen k * (gen (.inl i) * gen (.inr i))
  rw [mul_assoc,anti (j := .inr i) hl,mul_neg,← mul_assoc,anti (j := .inl i) hr,
    neg_mul,neg_neg,mul_assoc]

theorem plane_commute (i j : Half m) : Commute (plane i) (plane j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  exact Commute.mul_right (plane_gen (by simp [h]) (by simp)) (plane_gen (by simp) (by simp [h]))

/-- Scaling on one plane before dividing by a square root of its norm. -/
def factor (i : Half m) (a : ℂ) : Cl m := 1 + (a - 1) • plane i

theorem factor_one (i : Half m) : factor i 1 = 1 := by simp [factor]

theorem factor_commute (i j : Half m) (a b : ℂ) : Commute (factor i a) (factor j b) := by
  exact Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _)
    (((plane_commute i j).smul_left (a-1)).smul_right (b-1)))

theorem factor_mul (i : Half m) (a b : ℂ) : factor i (a*b) = factor i a * factor i b := by
  simp only [factor,add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,plane_sq]
  module

theorem factor_even (i : Half m) (a : ℂ) : involute (factor i a) = factor i a := by
  simp [factor,plane,gen]

theorem factor_norm (i : Half m) (a : ℂ) : reverse (factor i a) * factor i a = a • (1 : Cl m) := by
  simp only [factor,map_add,map_smul,reverse.map_one,reverse_plane,add_mul,mul_add,
    mul_one,one_mul,smul_mul_assoc,mul_smul_comm,sub_mul,plane_sq]
  module

/-- The product over a set of planes. -/
def partialLift (s : Finset (Half m)) (a : Half m → ℂ) : Cl m :=
  s.noncommProd (fun i => factor i (a i)) (fun _ _ _ _ _ => factor_commute _ _ _ _)

theorem partial_empty (a : Half m → ℂ) : partialLift ∅ a = 1 := rfl

theorem partial_insert {s : Finset (Half m)} {i : Half m} (hi : i ∉ s) (a : Half m → ℂ) :
    partialLift (insert i s) a = factor i (a i) * partialLift s a := by
  exact Finset.noncommProd_insert_of_notMem s i (fun j => factor j (a j))
    (fun _ _ _ _ _ => factor_commute _ _ _ _) hi

theorem partial_mul (s : Finset (Half m)) (a b : Half m → ℂ) :
    partialLift s (a*b) = partialLift s a * partialLift s b := by
  have e := Finset.noncommProd_mul_distrib (s := s) (fun i => factor i (a i))
    (fun i => factor i (b i)) (fun _ _ _ _ _ => factor_commute _ _ _ _)
    (fun _ _ _ _ _ => factor_commute _ _ _ _) (fun _ _ _ _ _ => factor_commute _ _ _ _)
  refine Eq.trans ?_ e
  exact Finset.noncommProd_congr (f := fun i => factor i ((a*b) i)) (s₁ := s)
    (g := (fun i => factor i (a i)) * (fun i => factor i (b i))) rfl
    (fun i _ => factor_mul i (a i) (b i)) (fun _ _ _ _ _ => factor_commute _ _ _ _)

theorem partial_one (s : Finset (Half m)) : partialLift s 1 = 1 := by
  induction s using Finset.induction_on with
  | empty => exact partial_empty _
  | @insert i s hi ih => rw [partial_insert hi, Pi.one_apply, factor_one,ih,mul_one]

theorem partial_even (s : Finset (Half m)) (a : Half m → ℂ) :
    involute (partialLift s a) = partialLift s a := by
  induction s using Finset.induction_on with
  | empty => rw [partial_empty,map_one]
  | @insert i s hi ih => rw [partial_insert hi,map_mul,factor_even,ih]

theorem partial_norm (s : Finset (Half m)) (a : Half m → ℂ) :
    reverse (partialLift s a) * partialLift s a = (∏ i ∈ s, a i) • (1 : Cl m) := by
  induction s using Finset.induction_on with
  | empty => simp [partial_empty]
  | @insert i s hi ih =>
    rw [partial_insert hi,reverse.map_mul,mul_assoc,← mul_assoc (reverse (factor _ _)),
      factor_norm,smul_mul_assoc,one_mul,mul_smul_comm,ih,smul_smul,Finset.prod_insert hi]

theorem factor_left (i : Half m) (a : ℂ) :
    factor i a * gen (.inl i) = a • (gen (.inl i) * factor i a) := by
  simp only [factor,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    plane_left,left_plane,smul_zero,add_zero]
  module

theorem factor_right (i : Half m) (a : ℂˣ) :
    factor i a * gen (.inr i) = (↑a⁻¹ : ℂ) • (gen (.inr i) * factor i a) := by
  simp only [factor,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    plane_right,right_plane,smul_zero,add_zero]
  rw [sub_smul,one_smul,add_sub_cancel,smul_smul,Units.inv_mul,one_smul]

theorem partial_commute {s : Finset (Half m)} (a : Half m → ℂ) (k : Index m)
    (h : ∀ i ∈ s, (.inl i : Index m) ≠ k ∧ (.inr i : Index m) ≠ k) :
    Commute (partialLift s a) (gen k) := by
  induction s using Finset.induction_on with
  | empty => rw [partial_empty]; exact Commute.one_left _
  | @insert i s hi ih =>
    rw [partial_insert hi]
    obtain ⟨hl,hr⟩ := h i (Finset.mem_insert_self _ _)
    exact Commute.mul_left (Commute.add_left (Commute.one_left _)
      ((plane_gen hl hr).smul_left (a i - 1))) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

open EllipticPosition

theorem partial_gen (a : Half m → ℂˣ) (k : Index m) :
    partialLift Finset.univ (fun i => (a i : ℂ)) * gen k =
      torus a k • (gen k * partialLift Finset.univ (fun i => (a i : ℂ))) := by
  cases k with
  | inl i =>
    have h := partial_commute (s := Finset.univ.erase i) (fun j => (a j : ℂ)) (.inl i)
      (by simp)
    rw [← Finset.insert_erase (Finset.mem_univ i),partial_insert (Finset.notMem_erase _ _),
      mul_assoc,h.eq,← mul_assoc,factor_left,smul_mul_assoc,mul_assoc]
    rfl
  | inr i =>
    have h := partial_commute (s := Finset.univ.erase i) (fun j => (a j : ℂ)) (.inr i)
      (by simp)
    rw [← Finset.insert_erase (Finset.mem_univ i),partial_insert (Finset.notMem_erase _ _),
      mul_assoc,h.eq,← mul_assoc,factor_right,smul_mul_assoc,mul_assoc]
    rfl

end Langlands.Endoscopy.Real.EllipticClifford
