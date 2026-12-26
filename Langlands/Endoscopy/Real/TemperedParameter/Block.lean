import Langlands.Endoscopy.Real.TemperedParameter.Monomial
import Langlands.Endoscopy.Real.AngularCharacter

/-! # Block data for monomial parameters of symplectic and odd orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter

/-! ## Unitary characters of `ℂˣ` -/

namespace UnitChar

theorem inv_apply (f : ComplexWeil →ₜ* ℂˣ) (z : ComplexWeil) : f⁻¹ z = (f z)⁻¹ := rfl

/-- The continuous character of `ℂˣ` given by a continuous multiplicative function of norm
one. -/
def mk (f : ComplexWeil → ℂ) (hf : Continuous f) (hn : ∀ z, ‖f z‖ = 1)
    (hm : ∀ z w, f (z * w) = f z * f w) : ComplexWeil →ₜ* ℂˣ where
  toFun z := Units.mk0 (f z) (fun h => by simpa [h] using hn z)
  map_one' := by
    apply Units.ext
    have h0 : f 1 ≠ 0 := fun h => by simpa [h] using hn 1
    have h := hm 1 1
    rw [mul_one] at h
    exact mul_right_injective₀ h0 (h.symm.trans (mul_one _).symm)
  map_mul' z w := Units.ext (hm z w)
  continuous_toFun := by
    have h0 : ∀ z, f z ≠ 0 := fun z h => by simpa [h] using hn z
    refine Units.continuous_iff.mpr ⟨hf, ?_⟩
    have e : (fun z => ((Units.mk0 (f z) (h0 z))⁻¹ : ℂˣ).val) = fun z => (f z)⁻¹ := by
      funext z; simp
    exact e ▸ hf.inv₀ h0

theorem mk_apply (f : ComplexWeil → ℂ) (hf : Continuous f) (hn : ∀ z, ‖f z‖ = 1)
    (hm : ∀ z w, f (z * w) = f z * f w) (z : ComplexWeil) : (mk f hf hn hm z : ℂ) = f z := rfl

theorem normSq_ne (z : ComplexWeil) : Complex.normSq (z : ℂ) ≠ 0 :=
  (Complex.normSq_pos.mpr z.ne_zero).ne'

/-- The character `z ↦ |z|_ℂ^{iν} = (z z̄)^{iν}`. -/
def norm (ν : ℝ) : ComplexWeil →ₜ* ℂˣ :=
  mk (fun z => Complex.exp (((ν * Real.log (Complex.normSq (z : ℂ)) : ℝ) : ℂ) * Complex.I))
    (by
      have h1 : Continuous fun z : ComplexWeil => Real.log (Complex.normSq (z : ℂ)) :=
        (Complex.continuous_normSq.comp Units.continuous_val).log normSq_ne
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const))
    (fun z => Complex.norm_exp_ofReal_mul_I _)
    (by
      intro z w
      simp only [Units.val_mul, map_mul, Real.log_mul (normSq_ne z) (normSq_ne w), mul_add,
        Complex.ofReal_add, add_mul, Complex.exp_add])

/-- The character `z ↦ (z/|z|)^k`. -/
def angular (k : ℤ) : ComplexWeil →ₜ* ℂˣ :=
  mk (angularCharacter k)
    (by
      have hd : ∀ z : ComplexWeil, (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := fun z =>
        div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
      exact (Units.continuous_val.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val))
        (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))).zpow₀ k
        (fun z => Or.inl (hd z)))
    (fun z => by
      simp [angularCharacter, norm_zpow, z.ne_zero])
    (by
      intro z w
      simp only [angularCharacter, Units.val_mul, norm_mul, Complex.ofReal_mul]
      rw [mul_div_mul_comm, mul_zpow])

theorem angular_apply (k : ℤ) (z : ComplexWeil) :
    (angular k z : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k := rfl

theorem norm_neg_one (ν : ℝ) : norm ν (-1) = 1 := by
  apply Units.ext
  simp [norm, mk_apply]

theorem norm_star (ν : ℝ) (z : ComplexWeil) : norm ν (star z) = norm ν z := by
  apply Units.ext
  simp [norm, mk_apply, Units.coe_star, Complex.normSq_conj]

theorem angular_neg_one (k : ℤ) : angular k (-1) = (-1) ^ k := by
  apply Units.ext
  simp [angular_apply]

theorem angular_neg (k : ℤ) (z : ComplexWeil) : angular (-k) z = (angular k z)⁻¹ := by
  apply Units.ext
  simp [angular_apply, zpow_neg]

theorem angular_star (k : ℤ) (z : ComplexWeil) : angular k (star z) = (angular k z)⁻¹ := by
  apply Units.ext
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hn : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have key : (starRingEnd ℂ) (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) =
      ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))
  rw [angular_apply, Units.val_inv_eq_inv_val, angular_apply, Units.coe_star]
  change ((starRingEnd ℂ) (z : ℂ) / ((‖(starRingEnd ℂ) (z : ℂ)‖ : ℝ) : ℂ)) ^ k = _
  rw [Complex.norm_conj, key, inv_zpow]

theorem norm_unit (ν : ℝ) (z : ComplexWeil) : ‖(norm ν z : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem angular_unit (k : ℤ) (z : ComplexWeil) : ‖(angular k z : ℂ)‖ = 1 := by
  simp [angular_apply, norm_zpow, z.ne_zero]

end UnitChar

open UnitChar

/-- Monomial data of a bounded representation of `W_ℝ` of dimension `s`: unitary characters
`ψ i` of `ℂˣ` on the coordinate lines and the monomial image `e_k ↦ f_k e_{π k}` of `j`. -/
structure GLDatum (s : ℕ) where
  ψ : Fin s → (ComplexWeil →ₜ* ℂˣ)
  π : Equiv.Perm (Fin s)
  f : Fin s → ℂˣ
  invol : ∀ i, π (π i) = i
  conj : ∀ i z, ψ (π i) (star z) = ψ i z
  sq : ∀ i, f (π i) * f i = ψ i (-1)
  unit : ∀ i z, ‖(ψ i z : ℂ)‖ = 1

namespace GLDatum

/-- The character `sgn^ε |·|^{iν}` of `GL_1(ℝ)`, seen on `W_ℝ`: `z ↦ |z|_ℂ^{iν}`,
`j ↦ (-1)^ε`. -/
def line (ε : Bool) (ν : ℝ) : GLDatum 1 where
  ψ _ := UnitChar.norm ν
  π := 1
  f _ := if ε then -1 else 1
  invol _ := rfl
  conj _ z := norm_star ν z
  sq _ := by rw [norm_neg_one]; cases ε <;> simp
  unit _ z := norm_unit ν z

/-- The representation `Ind_{W_ℂ}^{W_ℝ} ((z/|z|)^k |z|_ℂ^{iν})`. For `k ≥ 1` this is
the parameter for the discrete series of weight `k + 1` of `GL_2(ℝ)` twisted by
`|det|^{iν}`. At `k = 0` it splits into two lines. -/
def plane (k : ℕ) (ν : ℝ) : GLDatum 2 where
  ψ i := if i = 0 then angular k * UnitChar.norm ν else angular (-k) * UnitChar.norm ν
  π := Equiv.swap 0 1
  f i := if i = 0 then 1 else (-1) ^ k
  invol i := Equiv.swap_apply_self 0 1 i
  conj i z := by
    fin_cases i <;>
      simp [ContinuousMonoidHom.mul_apply, norm_star, angular_star, angular_neg]
  sq i := by
    fin_cases i
    · simp [ContinuousMonoidHom.mul_apply, norm_neg_one, angular_neg_one]
    · simp [ContinuousMonoidHom.mul_apply, norm_neg_one, angular_neg_one, zpow_neg]
      rw [← inv_pow, inv_neg_one]
  unit i z := by
    fin_cases i <;> simp [ContinuousMonoidHom.mul_apply, norm_unit, angular_unit]

end GLDatum

namespace MonomialDatum

variable {b : SplitBC.Family}

theorem size_add (b : SplitBC.Family) (n s : ℕ) :
    SplitBC.size (SplitBC.opposite b) (n + s) =
      s + (SplitBC.size (SplitBC.opposite b) n + s) := by
  cases b <;> simp only [SplitBC.size, SplitBC.opposite] <;> omega

/-- The coordinates after adding `s` outer coordinates on each side: the first `s`, the old
coordinates shifted by `s`, and the last `s` (numbered from the end). -/
def outerEquiv (b : SplitBC.Family) (n s : ℕ) :
    Fin s ⊕ Fin (SplitBC.size (SplitBC.opposite b) n) ⊕ Fin s ≃
      Fin (SplitBC.size (SplitBC.opposite b) (n + s)) :=
  (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (size_add b n s).symm))

variable {n s : ℕ}

theorem outerEquiv_inl (i : Fin s) : (outerEquiv b n s (.inl i)).val = i.val := by
  simp [outerEquiv]

theorem outerEquiv_mid (x : Fin (SplitBC.size (SplitBC.opposite b) n)) :
    (outerEquiv b n s (.inr (.inl x))).val = s + x.val := by
  simp [outerEquiv]

theorem outerEquiv_inr (i : Fin s) :
    (outerEquiv b n s (.inr (.inr i))).val =
      s + (SplitBC.size (SplitBC.opposite b) n + (s - (i.val + 1))) := by
  simp [outerEquiv, Fin.val_rev]

theorem rev_inl (i : Fin s) :
    (outerEquiv b n s (.inl i)).rev = outerEquiv b n s (.inr (.inr i)) := by
  apply Fin.ext
  rw [Fin.val_rev, outerEquiv_inl, outerEquiv_inr]
  have := size_add b n s
  have := i.isLt
  omega

theorem rev_mid (x : Fin (SplitBC.size (SplitBC.opposite b) n)) :
    (outerEquiv b n s (.inr (.inl x))).rev = outerEquiv b n s (.inr (.inl x.rev)) := by
  apply Fin.ext
  rw [Fin.val_rev, outerEquiv_mid, outerEquiv_mid, Fin.val_rev]
  have := size_add b n s
  have := x.isLt
  omega

theorem rev_inr (i : Fin s) :
    (outerEquiv b n s (.inr (.inr i))).rev = outerEquiv b n s (.inl i) := by
  rw [← rev_inl, Fin.rev_rev]

theorem gram_rev (c : SplitBC.Family) (m : ℕ) (a : Fin (SplitBC.size c m)) :
    SplitBC.gram c m ℂ a a.rev = if c = .sp ∧ m ≤ a.val then -1 else 1 := by
  simp [SplitBC.gram]

/-- The value of the form on the outer coordinates of the second half. -/
def outerSign (b : SplitBC.Family) : ℂˣ := if SplitBC.opposite b = .sp then -1 else 1

theorem outerSign_mul_self (b : SplitBC.Family) : outerSign b * outerSign b = 1 := by
  unfold outerSign; split_ifs <;> simp

theorem outerSign_inv (b : SplitBC.Family) : (outerSign b)⁻¹ = outerSign b := by
  unfold outerSign; split_ifs <;> simp

theorem gram_inl (i : Fin s) :
    SplitBC.gram (SplitBC.opposite b) (n + s) ℂ (outerEquiv b n s (.inl i))
      (outerEquiv b n s (.inr (.inr i))) = 1 := by
  rw [← rev_inl, gram_rev, outerEquiv_inl, ite_eq_right]
  exact fun h => absurd h.2 (by have := i.isLt; omega)

theorem gram_inr (i : Fin s) :
    SplitBC.gram (SplitBC.opposite b) (n + s) ℂ (outerEquiv b n s (.inr (.inr i)))
      (outerEquiv b n s (.inl i)) = outerSign b := by
  rw [← rev_inr, gram_rev, outerEquiv_inr, outerSign]
  by_cases h : SplitBC.opposite b = .sp
  · have hs : SplitBC.size (SplitBC.opposite b) n = 2 * n := by rw [h]; rfl
    rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
    simp
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]
    simp

theorem gram_mid (x : Fin (SplitBC.size (SplitBC.opposite b) n)) :
    SplitBC.gram (SplitBC.opposite b) (n + s) ℂ (outerEquiv b n s (.inr (.inl x)))
      (outerEquiv b n s (.inr (.inl x.rev))) = SplitBC.gram (SplitBC.opposite b) n ℂ x x.rev := by
  rw [← rev_mid, gram_rev, gram_rev, outerEquiv_mid]
  by_cases h : SplitBC.opposite b = .sp ∧ n ≤ x.val
  · rw [ite_eq_left ⟨h.1, by omega⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, by omega⟩), ite_eq_right h]

/-- Adding a block `E` on the outer coordinates: `E` on the first `s` coordinates and its
dual on the last `s` coordinates. -/
def addOuter (E : GLDatum s) (D : MonomialDatum b n) : MonomialDatum b (n + s) where
  χ i := Sum.elim E.ψ (Sum.elim D.χ fun k => (E.ψ k)⁻¹) ((outerEquiv b n s).symm i)
  σ := (outerEquiv b n s).permCongr (Equiv.sumCongr E.π (Equiv.sumCongr D.σ E.π))
  d i := Sum.elim E.f (Sum.elim D.d fun k => (E.f k)⁻¹) ((outerEquiv b n s).symm i)
  rev i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k <;>
      simp [Equiv.permCongr_apply, rev_inl, rev_mid, rev_inr, D.rev]
  dual i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k <;>
      simp [rev_inl, rev_mid, rev_inr, D.dual, UnitChar.inv_apply]
  conj i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k <;>
      simp [Equiv.permCongr_apply, E.conj, D.conj, UnitChar.inv_apply]
  invol i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k <;>
      simp [Equiv.permCongr_apply, E.invol, D.invol]
  sq i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k
    · simpa [Equiv.permCongr_apply] using E.sq k
    · simpa [Equiv.permCongr_apply] using D.sq x
    · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.elim_inr, UnitChar.inv_apply]
      rw [← E.sq k, mul_inv]
  form i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k
    · simp [Equiv.permCongr_apply, rev_inl, gram_inl]
    · simpa [Equiv.permCongr_apply, rev_mid, gram_mid] using D.form x
    · simp [Equiv.permCongr_apply, rev_inr, gram_inr]
  unit i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n s).surjective i
    rcases x with k | x | k <;>
      simp [E.unit, D.unit, UnitChar.inv_apply, Units.val_inv_eq_inv_val]
  det h := by
    obtain ⟨h1, h2⟩ := D.det h
    constructor
    · intro z
      rw [← Fintype.prod_equiv (outerEquiv b n s) _ _ (fun _ => rfl)]
      simp only [Fintype.prod_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        UnitChar.inv_apply, Units.val_inv_eq_inv_val]
      rw [h1 z, one_mul, Finset.prod_inv_distrib, mul_inv_cancel₀]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => (E.ψ k z).ne_zero
    · rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
        mul_left_comm, Int.units_mul_self, mul_one,
        ← Fintype.prod_equiv (outerEquiv b n s) _ _ (fun _ => rfl)]
      simp only [Fintype.prod_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Units.val_inv_eq_inv_val]
      have hne : ∏ k, (E.f k : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (E.f k).ne_zero
      rw [Finset.prod_inv_distrib]
      calc _ = (↑↑(Equiv.Perm.sign D.σ) * ∏ i, (D.d i : ℂ)) *
            ((∏ k, (E.f k : ℂ)) * (∏ k, (E.f k : ℂ))⁻¹) := by ring
        _ = 1 := by rw [h2, mul_inv_cancel₀ hne, one_mul]

/-- The permutation swapping the endpoints and acting by `τ` inside. It is involutive
when `τ` is involutive. -/
def crossPerm {M : ℕ} (τ : Equiv.Perm (Fin M)) : Equiv.Perm (Fin 1 ⊕ Fin M ⊕ Fin 1) :=
  Equiv.swap (.inl 0) (.inr (.inr 0)) * Equiv.sumCongr 1 (Equiv.sumCongr τ 1)

theorem crossPerm_inl {M : ℕ} (τ : Equiv.Perm (Fin M)) (k : Fin 1) :
    crossPerm τ (.inl k) = .inr (.inr 0) := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [crossPerm]

theorem crossPerm_mid {M : ℕ} (τ : Equiv.Perm (Fin M)) (x : Fin M) :
    crossPerm τ (.inr (.inl x)) = .inr (.inl (τ x)) := by
  simp [crossPerm, Equiv.swap_apply_of_ne_of_ne]

theorem crossPerm_inr {M : ℕ} (τ : Equiv.Perm (Fin M)) (k : Fin 1) :
    crossPerm τ (.inr (.inr k)) = .inl 0 := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [crossPerm]

theorem sign_crossPerm {M : ℕ} (τ : Equiv.Perm (Fin M)) :
    Equiv.Perm.sign (crossPerm τ) = -Equiv.Perm.sign τ := by
  rw [crossPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp),
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr]
  simp

/-- Adding a hyperbolic pair of outer coordinates carrying `(z/|z|)^m` and its inverse,
exchanged by `j`. The image of `j` on the old coordinates is multiplied by `-1`. -/
def addCross (m : ℤ) (hm : (-1 : ℂˣ) ^ m = outerSign b) (D : MonomialDatum b n) :
    MonomialDatum b (n + 1) where
  χ i := Sum.elim (fun _ => angular m) (Sum.elim D.χ fun _ => (angular m)⁻¹)
    ((outerEquiv b n 1).symm i)
  σ := (outerEquiv b n 1).permCongr (crossPerm D.σ)
  d i := Sum.elim (fun _ => 1) (Sum.elim (fun x => -D.d x) fun _ => outerSign b)
    ((outerEquiv b n 1).symm i)
  rev i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [Equiv.permCongr_apply, rev_inl, rev_inr, crossPerm_inl, crossPerm_inr]
    · simp [Equiv.permCongr_apply, rev_mid, crossPerm_mid, D.rev]
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [Equiv.permCongr_apply, rev_inl, rev_inr, crossPerm_inl, crossPerm_inr]
  dual i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k <;>
      simp [rev_inl, rev_mid, rev_inr, D.dual, UnitChar.inv_apply]
  conj i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k <;>
      simp [Equiv.permCongr_apply, crossPerm_inl, crossPerm_mid, crossPerm_inr, D.conj,
        UnitChar.inv_apply, angular_star]
  invol i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [Equiv.permCongr_apply, crossPerm_inl, crossPerm_inr]
    · simp [Equiv.permCongr_apply, crossPerm_mid, D.invol]
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [Equiv.permCongr_apply, crossPerm_inl, crossPerm_inr]
  sq i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k
    · simp [Equiv.permCongr_apply, crossPerm_inl, angular_neg_one, hm]
    · simpa [Equiv.permCongr_apply, crossPerm_mid] using D.sq x
    · simp [Equiv.permCongr_apply, crossPerm_inr, UnitChar.inv_apply, angular_neg_one, hm,
        outerSign_inv]
  form i := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, crossPerm_inl, rev_inl, rev_inr,
        Sum.elim_inl, Sum.elim_inr, gram_inl, gram_inr, Units.val_one, one_mul]
      rw [← Units.val_mul, outerSign_mul_self, Units.val_one]
    · simpa [Equiv.permCongr_apply, crossPerm_mid, rev_mid, gram_mid] using D.form x
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [Equiv.permCongr_apply, crossPerm_inr, rev_inl, rev_inr, gram_inl, gram_inr]
  unit i z := by
    obtain ⟨x, rfl⟩ := (outerEquiv b n 1).surjective i
    rcases x with k | x | k <;>
      simp [D.unit, UnitChar.inv_apply, Units.val_inv_eq_inv_val, angular_unit]
  det h := by
    obtain ⟨h1, h2⟩ := D.det h
    have hs : outerSign b = 1 := by simp [outerSign, h]
    have hodd : SplitBC.size (SplitBC.opposite b) n = 2 * n + 1 := by rw [h]; rfl
    constructor
    · intro z
      rw [← Fintype.prod_equiv (outerEquiv b n 1) _ _ (fun _ => rfl)]
      simp only [Fintype.prod_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        UnitChar.inv_apply, Units.val_inv_eq_inv_val, Finset.univ_unique, Finset.prod_singleton]
      rw [h1 z, one_mul, mul_inv_cancel₀ (angular m z).ne_zero]
    · rw [Equiv.Perm.sign_permCongr, sign_crossPerm,
        ← Fintype.prod_equiv (outerEquiv b n 1) _ _ (fun _ => rfl)]
      simp only [Fintype.prod_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Finset.univ_unique, Finset.prod_singleton, hs, Units.val_one, Units.val_neg, one_mul,
        mul_one]
      have hp : (-1 : ℂ) ^ SplitBC.size (SplitBC.opposite b) n = -1 := by
        rw [hodd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hp]
      simp only [Int.cast_neg, neg_one_mul, neg_mul_neg]
      exact h2

/-- The datum of rank zero: the trivial parameter. -/
def base (b : SplitBC.Family) : MonomialDatum b 0 where
  χ _ := 1
  σ := 1
  d _ := 1
  rev _ := rfl
  dual _ _ := by simp
  conj _ _ := rfl
  invol _ := rfl
  sq _ := by simp
  form _ := by simp
  unit _ _ := by simp
  det _ := ⟨fun _ => by simp, by simp⟩

/-- The discrete datum with characters `(z/|z|)^{m_i}` on hyperbolic pairs exchanged by
`j`. -/
def residual : (r : ℕ) → (m : Fin r → ℤ) → (∀ i, (-1 : ℂˣ) ^ m i = outerSign b) →
    MonomialDatum b r
  | 0, _, _ => base b
  | r + 1, m, hm => addCross (m 0) (hm 0) (residual r (Fin.tail m) fun i => hm i.succ)

/-- Adding the `GL_1(ℝ)` blocks `sgn^{ε_i} |·|^{iν_i}`. -/
def addLines : (a : ℕ) → (Fin a → Bool × ℝ) → MonomialDatum b n → MonomialDatum b (n + a)
  | 0, _, D => D
  | a + 1, L, D => (addOuter (n := n + a) (GLDatum.line (L 0).1 (L 0).2)
      (addLines a (Fin.tail L) D) : MonomialDatum b (n + a + 1))

/-- Adding the `GL_2(ℝ)` blocks of weight `k_i + 1` twisted by `|det|^{iν_i}`. -/
def addPlanes : (c : ℕ) → (Fin c → ℕ × ℝ) → MonomialDatum b n → MonomialDatum b (n + 2 * c)
  | 0, _, D => D
  | c + 1, P, D => (addOuter (n := n + 2 * c) (GLDatum.plane (P 0).1 (P 0).2)
      (addPlanes c (Fin.tail P) D) : MonomialDatum b (n + 2 * c + 2))

end MonomialDatum

/-- Monomial block data of `Sp_{2n}(ℝ)` (`b = .sp`) or split `SO_{2n+1}` (`b = .oddSO`): `GL_1(ℝ)`
blocks `sgn^{ε} |·|^{iν}`, `GL_2(ℝ)` blocks of weight `k + 1` twisted by `|det|^{iν}`, and
weights `m_i` of a residual group of the same type, of the parity `(-1)^{m_i} = outerSign b`
(even for `Sp`, odd for `SO_{odd}`). -/
structure BCData (b : SplitBC.Family) where
  lines : ℕ
  planes : ℕ
  residualRank : ℕ
  line : Fin lines → Bool × ℝ
  plane : Fin planes → ℕ × ℝ
  weight : Fin residualRank → ℤ
  parity : ∀ i, (-1 : ℂˣ) ^ weight i = MonomialDatum.outerSign b

namespace BCData

variable {b : SplitBC.Family}

/-- The rank `n` of the group. -/
def rank (D : BCData b) : ℕ := D.residualRank + D.lines + 2 * D.planes

/-- The monomial datum: residual pairs innermost, then the `GL_1` and the `GL_2` blocks. -/
def datum (D : BCData b) : MonomialDatum b D.rank :=
  MonomialDatum.addPlanes D.planes D.plane
    (MonomialDatum.addLines D.lines D.line
      (MonomialDatum.residual D.residualRank D.weight D.parity))

/-- The bounded parameter of block data of positive rank. -/
def parameter (D : BCData b) {m : ℕ} (h : D.rank = m + 1) : StandardParameter (.bc b m) :=
  (h ▸ D.datum).toParameter

end BCData

end Langlands.Endoscopy.Real.TemperedParameter
