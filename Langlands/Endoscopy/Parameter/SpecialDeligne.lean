import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.DeligneExtension
import Langlands.WeilDeligne.SpecialBlocks
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Deligne action on an uncentered special block -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.DeligneExtension
open GlobalGL Polynomial WeilDeligneRepresentation

/-- A regular matrix coefficient together with its specified upper root derivative. -/
def Coeff (f : SL₂ → ℂ) (c : ℂ) : Prop :=
  Regular f ∧ HasDerivAt (fun z => f (deligneRoot z)) c 0

variable {f g : SL₂ → ℂ} {c d : ℂ}

theorem Coeff.add (h : Coeff f c) (k : Coeff g d) :
    Coeff (fun s => f s + g s) (c+d) := ⟨h.1.add k.1, h.2.add k.2⟩

theorem Coeff.mul_const (h : Coeff f c) (b : ℂ) :
    Coeff (fun s => f s * b) (c*b) := ⟨h.1.mul (regular_const _), h.2.mul_const _⟩

theorem coeff_sum {ι : Type*} [Fintype ι] {r : ι → SL₂ → ℂ} {a : ι → ℂ}
    (h : ∀ i, Coeff (r i) (a i)) : Coeff (fun s => ∑ i, r i s) (∑ i, a i) :=
  ⟨regular_sum (fun i => (h i).1), HasDerivAt.fun_sum fun i _ => (h i).2⟩

variable (n : ℕ+)

private theorem entry_coeff (i j : Fin n) :
    Coeff (fun s => arthurEntry n s i j) (if j.val = i.val + 1 then (j.val : ℂ) else 0) := by
  constructor
  · let x (k : Fin 2) : Polynomial (MvPolynomial (Fin 2 × Fin 2) ℂ) :=
      C (MvPolynomial.X (0, k)) + C (MvPolynomial.X (1, k)) * X
    refine ⟨(x 0 ^ ((n : ℕ) - 1 - j.val) * x 1 ^ j.val).coeff i.val, fun s => ?_⟩
    rw [← coeff_map]
    simp [x, entries, arthurEntry]
  · have he (z : ℂ) : arthurEntry n (deligneRoot z) i j =
        z ^ (j.val - i.val) * (j.val.choose i.val : ℂ) := by
      simp [arthurEntry, deligneRoot, add_comm (C z), coeff_X_add_C_pow]
    simp only [he]
    have h := ((hasDerivAt_id' (0 : ℂ)).pow (j.val - i.val)).mul_const (j.val.choose i.val : ℂ)
    by_cases hj : j.val = i.val + 1
    · simpa [hj, Nat.choose_succ_self_right] using h
    · rw [ite_eq_right hj]
      by_cases hji : j.val ≤ i.val
      · simpa [Nat.sub_eq_zero_of_le hji] using h
      · have hn : j.val - i.val - 1 ≠ 0 := by omega
        simpa [zero_pow hn] using h

private theorem fact_ne_zero (i : ℕ) : (i.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Send uncentered coordinates to divided powers in reverse order. -/
def divided : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := v i.rev / (i.val.factorial : ℂ)
  invFun v i := v i.rev * (i.rev.val.factorial : ℂ)
  left_inv v := by ext i; simp only [Fin.rev_rev]; exact div_mul_cancel₀ _ (fact_ne_zero _)
  right_inv v := by ext i; simp only [Fin.rev_rev]; exact mul_div_cancel_right₀ _ (fact_ne_zero _)
  map_add' x y := by ext i; simp [add_div]
  map_smul' a v := by ext i; simp [mul_div_assoc]

private theorem raising_divided (v : Fin n → ℂ) (i : Fin n) :
    (divided n) (Special.raising ℂ n v) i = ∑ j : Fin n,
      (if j.val = i.val + 1 then (j.val : ℂ) else 0) * divided n v j := by
  change Special.raising ℂ n v i.rev / (i.val.factorial : ℂ) = _
  rw [Special.raising_apply]
  have he : i.rev.val = n.val - 1 - i.val := by rw [Fin.val_rev]; omega
  split_ifs with hi
  · let k : Fin n := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left (show k.val = i.val+1 from rfl)]
      have hk : (⟨i.rev.val - 1, by omega⟩ : Fin n) = k.rev := by
        apply Fin.ext
        rw [Fin.val_rev k]
        change i.rev.val - 1 = n.val - (i.val + 1 + 1)
        omega
      rw [hk]
      change _ = ((i.val + 1 : ℕ) : ℂ) * (v k.rev / ((i.val + 1).factorial : ℂ))
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((i.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp
    · intro j _ hj
      rw [ite_eq_right (show j.val ≠ i.val+1 from fun h => hj (Fin.ext h)), zero_mul]
    · simp
  · rw [zero_div, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (show j.val ≠ i.val + 1 by omega), zero_mul]

/-- The degree `n-1` symmetric power on the uncentered coordinates. -/
def specialAction : Representation ℂ SL₂ (Fin n → ℂ) :=
  ((LinearEquiv.conjAlgEquiv ℂ (divided n).symm).toMonoidHom.comp
    Matrix.toLinAlgEquiv'.toMonoidHom).comp ((Units.coeHom _).comp (arthurHom n))

private theorem specialAction_app (s : SL₂) (v : Fin n → ℂ) (i : Fin n) :
    divided n (specialAction n s v) i = ∑ j : Fin n, arthurEntry n s i j * divided n v j := by
  change divided n ((divided n).symm (Matrix.toLin' (arthurHom n s).val (divided n v))) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem specialAction_coeff (v : Fin n → ℂ) (l : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    Coeff (fun s => l (specialAction n s v)) (l (Special.raising ℂ n v)) := by
  have h (i : Fin n) : Coeff (fun s => divided n (specialAction n s v) i)
      (divided n (Special.raising ℂ n v) i) := by
    simp only [specialAction_app, raising_divided]
    exact coeff_sum (fun j => (entry_coeff n i j).mul_const _)
  let b := Pi.basisFun ℂ (Fin n)
  have e (w : Fin n → ℂ) : l w = ∑ i, divided n w i * l ((divided n).symm (b i)) := by
    conv => lhs; rw [← (divided n).symm_apply_apply w, ← b.sum_repr (divided n w)]
    simp [map_sum, b]
  rw [e (Special.raising ℂ n v), show (fun s => l (specialAction n s v)) = _ from
    funext (fun s => e (specialAction n s v))]
  exact coeff_sum (fun i => (h i).mul_const _)

variable {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ν : WeilNorm W) (χ : W →* ℂˣ)

private theorem entry_diag (w : W) (i j : Fin n) :
    arthurEntry n (ν.diagonal w) i j = if i = j then
      (ν.half w : ℂ) ^ (n.val - 1 - i.val) * (ν.half w : ℂ)⁻¹ ^ i.val else 0 := by
  have h00 : (ν.diagonal w).val 0 0 = (ν.half w : ℂ) := rfl
  have h01 : (ν.diagonal w).val 0 1 = 0 := rfl
  have h10 : (ν.diagonal w).val 1 0 = 0 := rfl
  have h11 : (ν.diagonal w).val 1 1 = (ν.half w : ℂ)⁻¹ := rfl
  rw [arthurEntry, h00, h01, h10, h11, map_zero, zero_mul, add_zero, zero_add, mul_pow,
    ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  simp only [Fin.val_inj]
  split_ifs with h
  · subst j; rfl
  · rfl

/-- Twist the centered weights by the half norm to the power `n-1`. -/
def specialLift : Representation ℂ (W × SL₂) (Fin n → ℂ) where
  toFun t := (ν.half t.1 : ℂ) ^ (n.val-1) • specialAction n t.2
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, smul_smul, mul_comm]

theorem specialLift_graph (h : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ)) (w : W) :
    specialLift n ν (w,ν.diagonal w) = Special.action χ n w := by
  have hp : (ν.half w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne'
  have hs : (χ w : ℂ) = (ν.half w : ℂ)^2 := by
    rw [h, ← Complex.ofReal_pow, show ν.half w = Real.sqrt (ν.norm w) from rfl,
      Real.sq_sqrt (ν.positive w).le]
  apply LinearMap.ext
  intro v
  apply (divided n).injective
  ext i
  change divided n (((ν.half w : ℂ) ^ (n.val-1)) • specialAction n (ν.diagonal w) v) i = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, specialAction_app]
  simp only [entry_diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change _ = Special.action χ n w v i.rev / (i.val.factorial : ℂ)
  rw [Special.action_apply, hs, Fin.val_rev, ← pow_mul]
  have e : n.val - (i.val+1) = n.val-1-i.val := by omega
  have hj : n.val-1 = n.val-1-i.val + i.val := by omega
  rw [e, two_mul, pow_add, show (ν.half w : ℂ) ^ (n.val-1) =
    (ν.half w : ℂ) ^ (n.val-1-i.val) * (ν.half w : ℂ) ^ i.val by rw [← pow_add, ← hj]]
  change _ * (_ * (v i.rev / (i.val.factorial : ℂ))) = _
  rw [inv_pow]
  field_simp

end Langlands.Endoscopy.Parameter.DeligneExtension
