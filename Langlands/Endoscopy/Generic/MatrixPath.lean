import Langlands.Endoscopy.Generic.Exponential
import Langlands.Endoscopy.Generic.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace Langlands.Endoscopy.Generic.Jordan
open Parameter Polynomial
open scoped BigOperators

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

private theorem powers (s : Mat n) (hs : Module.End.IsSemisimple (Matrix.toLin' s))
    (i j : Fin n) : (fun m : ℕ => fun _ : ℂ => (s ^ m) i j) ∈ functions := by
  have h (x : Fin n → ℂ) : (fun m : ℕ => fun _ : ℂ => ((Matrix.toLin' s ^ m) x) i) ∈
      functions := by
    have hx : x ∈ ⨆ a, Module.End.eigenspace (Matrix.toLin' s) a := by
      rw [hs.iSup_eigenspace_eq_top]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v =>
      (fun m : ℕ => fun _ : ℂ => ((Matrix.toLin' s ^ m) v) i) ∈ functions) hx ?_
      (by simp only [map_zero, Pi.zero_apply]; exact const_mem 0) ?_
    · intro a v hv
      by_cases hv₀ : v = 0
      · subst v; simp only [map_zero, Pi.zero_apply]; exact const_mem 0
      have he : Module.End.HasEigenvector (Matrix.toLin' s) a v := ⟨hv, hv₀⟩
      simpa [he.pow_apply] using atom_mem a (C (v i))
    · intro v w hv hw
      simp only [map_add, Pi.add_apply]
      exact functions.add_mem hv hw
  have hh := h (Pi.single j 1)
  simpa only [← Matrix.toLin'_pow, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.col_apply] using hh

private def binom (k : ℕ) : ℂ[X] := C (k.factorial : ℂ)⁻¹ * descPochhammer ℂ k

private theorem binom_nat (m k : ℕ) : (binom k).eval (m : ℂ) = m.choose k := by
  have h : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [binom, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ h]

private def unip (N : Mat n) (d : ℕ) (t : ℂ) : Mat n :=
  ∑ k ∈ Finset.range d, (binom k).eval t • N ^ k

private theorem unip_nat {N : Mat n} {d : ℕ} (hd : N ^ d = 0) (m : ℕ) :
    unip N d (m : ℂ) = (N + 1) ^ m := by
  rw [unip, (Commute.one_right N).add_pow]
  simp only [binom_nat, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, one_pow, mul_one,
    Nat.cast_comm (m.choose _) (N ^ _)]
  apply Finset.sum_congr_of_eq_on_inter
  · intro k hk hk'
    simp only [Finset.mem_range, not_lt] at hk'
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk')]
  · intro k hk hk'
    simp only [Finset.mem_range, not_lt] at hk'
    simp [pow_eq_zero_of_le hk' hd]
  · intros; rfl

private theorem sum_mem {ι : Type} (s : Finset ι) (f : ι → Family)
    (h : ∀ k, f k ∈ functions) :
    (fun m t => ∑ k ∈ s, f k m t) ∈ functions := by
  convert (show (∑ k ∈ s, f k) ∈ functions from functions.sum_mem fun k _ => h k) using 1
  ext m t : 2
  simp [Finset.sum_apply]

private theorem unip_mem (N : Mat n) (d : ℕ) (i j : Fin n) :
    (fun _ : ℕ => fun t : ℂ => unip N d t i j) ∈ functions := by
  simp only [unip, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_mem _ (fun k _ t => (binom k).eval t * (N ^ k) i j)
    fun k => mul_mem (poly_mem (binom k)) (const_mem _)

private theorem unip_cont (N : Mat n) (d : ℕ) : Continuous (unip N d) := by
  unfold unip
  exact continuous_finsetSum _ fun k _ => (binom k).continuous.smul continuous_const

private theorem product_mem {A B : ℕ → ℂ → Mat n}
    (hA : ∀ i j, (fun m t => A m t i j) ∈ functions)
    (hB : ∀ i j, (fun m t => B m t i j) ∈ functions) (i j : Fin n) :
    (fun m t => (A m t * B m t) i j) ∈ functions := by
  simp only [Matrix.mul_apply]
  exact sum_mem _ (fun k m t => A m t i k * B m t k j) fun k => mul_mem (hA i k) (hB k j)

private theorem unit_decomp {R : Type} [Ring R] (x : Rˣ) (r : R)
    (hr : IsNilpotent r) (hc : Commute x.val r) :
    ∃ s : Rˣ, s.val = x.val - r ∧ ∃ N : R, IsNilpotent N ∧ Commute s.val N ∧
      x.val = s.val * (N + 1) := by
  have hu := hr.neg.isUnit_add_left_of_commute x.isUnit hc.symm.neg_left
  let s : Rˣ := hu.unit
  have hs₀ : s.val = x.val - r := by rw [sub_eq_add_neg]; exact hu.unit_spec
  have hsr : Commute s.val r := by rw [hs₀]; exact hc.sub_left (Commute.refl r)
  have hsn : Commute s.val (↑s⁻¹ * r : R) := (Commute.refl s.val).units_inv_right.mul_right hsr
  refine ⟨s, hs₀, ↑s⁻¹ * r, ?_, hsn, ?_⟩
  · exact ((s⁻¹).isUnit.isNilpotent_unit_mul_of_commute_iff hsr.units_inv_left.symm).mpr hr
  · rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, mul_one, hs₀]
    abel

private theorem decompose (x : ComplexGL n) :
    ∃ s : ComplexGL n, Module.End.IsSemisimple (Matrix.toLin' s.val) ∧
      ∃ N : Mat n, IsNilpotent N ∧ Commute s.val N ∧ x.val = s.val * (N + 1) := by
  let e : Mat n ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨a, ha, b, _, hn, hs, he⟩ := (e x.val).exists_isNilpotent_isSemisimple
  let r := e.symm a
  have hr : IsNilpotent r := hn.map e.symm
  have hc : Commute x.val r := by
    simpa [r] using (Algebra.commute_of_mem_adjoin_self ha).map e.symm
  obtain ⟨s,hs₀,hN⟩ := unit_decomp x r hr hc
  refine ⟨s, ?_, hN⟩
  change (e s.val).IsSemisimple
  rw [hs₀, map_sub, he]
  simpa [r] using hs

private theorem identity_at_one {A B : ℕ → ℂ → Mat n}
    (hA : ∀ i j, (fun m t => A m t i j) ∈ functions)
    (hB : ∀ i j, (fun m t => B m t i j) ∈ functions)
    (h : ∀ m : ℕ, A m m = B m m) (t : ℂ) : A 1 t = B 1 t := by
  ext i j
  apply sub_eq_zero.mp
  apply at_one (functions.sub_mem (hA i j) (hB i j)) _ t
  intro m
  change A m m i j - B m m i j = 0
  rw [h, sub_self]

private theorem unip_units {N : Mat n} {d : ℕ} (hd : N ^ d = 0) :
    ∃ f : ℂ → ComplexGL n, Continuous f ∧ ∀ t, (f t).val = unip N d t := by
  let u : ComplexGL n := (show IsNilpotent N from ⟨d, hd⟩).isUnit_add_one.unit
  have hu : u.val = N + 1 := rfl
  let M : Mat n := ↑u⁻¹ * (-N)
  have hM : IsNilpotent M := by
    have h : Commute (↑u) (-N) := ((Commute.refl N).add_left (Commute.one_left _)).neg_right
    exact ((u⁻¹).isUnit.isNilpotent_unit_mul_of_commute_iff h.units_inv_left.symm).mpr
      (show IsNilpotent N from ⟨d, hd⟩).neg
  have hv : M + 1 = ↑u⁻¹ := by
    have e : (↑u⁻¹ : Mat n) * u.val = 1 := u.inv_val
    rw [hu, mul_add, mul_one] at e
    unfold M
    rw [mul_neg, ← e, neg_add_cancel_left]
  obtain ⟨b, hb⟩ := hM
  have left (t : ℂ) : unip N d t * unip M b t = 1 := by
    refine identity_at_one (A := fun _ t => unip N d t * unip M b t) (B := fun _ _ => 1)
      (product_mem (A := fun _ => unip N d) (B := fun _ => unip M b)
        (unip_mem _ _) (unip_mem _ _)) (fun i j => const_mem _) ?_ t
    intro m
    rw [unip_nat hd, unip_nat hb, hv, ← hu, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  have right (t : ℂ) : unip M b t * unip N d t = 1 := by
    refine identity_at_one (A := fun _ t => unip M b t * unip N d t) (B := fun _ _ => 1)
      (product_mem (A := fun _ => unip M b) (B := fun _ => unip N d)
        (unip_mem _ _) (unip_mem _ _)) (fun i j => const_mem _) ?_ t
    intro m
    rw [unip_nat hb, unip_nat hd, hv, ← hu, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  refine ⟨fun t => ⟨unip N d t, unip M b t, left t, right t⟩, ?_, fun _ => rfl⟩
  exact Units.continuous_iff.mpr ⟨unip_cont _ _, unip_cont _ _⟩

private theorem eval_mem {A : ℕ → ℂ → Mat n}
    (hA : ∀ i j, (fun m t => A m t i j) ∈ functions)
    (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun m t => MvPolynomial.eval (fun ij => A m t ij.1 ij.2) p) ∈ functions := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const_mem c
  | add p q hp hq => simp only [map_add]; exact functions.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hp (hA _ _)

theorem path (x : ComplexGL n) :
    ∃ f : ℂ → ComplexGL n, Continuous f ∧ f 1 = x ∧
    Module.End.IsSemisimple (Matrix.toLin' (f 0).val) ∧
    (∀ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ m : ℕ, MvPolynomial.eval (fun ij => (x ^ m).val ij.1 ij.2) p = 0) →
        ∀ t, MvPolynomial.eval (fun ij => (f t).val ij.1 ij.2) p = 0) ∧
    ∀ z : ComplexGL n, z * x = x * z → ∀ t, z * f t = f t * z := by
  obtain ⟨s, hs, N, ⟨d, hd⟩, hcomm, hx⟩ := decompose x
  obtain ⟨f,hf,hval⟩ := unip_units hd
  let A : ℕ → ℂ → Mat n := fun m t => s.val ^ m * unip N d t
  have hA : ∀ i j, (fun m t => A m t i j) ∈ functions :=
    product_mem (A := fun m _ => s.val ^ m) (B := fun _ => unip N d)
      (powers _ hs) (unip_mem _ _)
  have he (m : ℕ) : A m m = (x ^ m).val := by
    unfold A
    rw [unip_nat hd, Units.val_pow_eq_pow_val, hx, (hcomm.add_right (Commute.one_right _)).mul_pow]
  have he₁ (t : ℂ) : (s * f t).val = A 1 t := by simp [A, hval]
  refine ⟨fun t => s * f t, continuous_const.mul hf, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    simpa [← he₁] using he 1
  · have h₀ : (f 0).val = 1 := by simpa [hval] using unip_nat hd 0
    simpa [h₀] using hs
  · intro p hp t
    rw [he₁]
    exact at_one (eval_mem hA p) (by intro m; simpa only [he] using hp m) t
  · intro z hz t
    apply Units.ext
    change z.val * (s * f t).val = (s * f t).val * z.val
    rw [he₁]
    refine identity_at_one (A := fun m t => z.val * A m t) (B := fun m t => A m t * z.val)
      (product_mem (A := fun _ _ => z.val) (B := A) (fun i j => const_mem _) hA)
      (product_mem (A := A) (B := fun _ _ => z.val) hA (fun i j => const_mem _)) ?_ t
    intro m
    rw [he]
    exact congrArg Units.val ((show Commute z x from hz).pow_right m).eq

end Langlands.Endoscopy.Generic.Jordan
