import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Shimura.Coefficients.SimilitudeIdempotentTorus
import Langlands.Shimura.Coefficients.SimilitudeUnipotentCurves
import Mathlib.Data.Fin.Rev

/-! # Differentiating a regular highest weight in a split chart -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open scoped TensorProduct

variable {k A S J W : Type} [Field k] [Ring A] [Algebra k A] [Field S] [Algebra k S]
  {σ : AlgebraInvolution k A} {n : ℕ} [Fintype J] [DecidableEq J] (χ : SplitChart σ S J n)
  [AddCommGroup W] [Module k W] (ρ : σ.AlgebraicRepresentation W)

/-- The embedding of a single matrix factor, supported at `j`. -/
def SplitChart.singleLinear (j : J) : Matrix (Fin n) (Fin n) S →ₗ[S] (S ⊗[k] A) :=
  χ.equiv.symm.toLinearMap.comp (LinearMap.single S (fun _ : J => Matrix (Fin n) (Fin n) S) j)

@[simp] theorem SplitChart.equiv_singleLinear (j : J) (M : Matrix (Fin n) (Fin n) S) :
    χ.equiv (χ.singleLinear j M) = Pi.single j M := χ.equiv.apply_symm_apply _

/-- In a nonzero matrix size the partner map of a split chart is involutive. -/
theorem SplitChart.involutive_conj (hn : 0 < n) : Function.Involutive χ.conj := by
  intro j
  let r : Fin n := ⟨0, hn⟩
  have he (X : S ⊗[k] A) : χ.equiv X j r r = χ.equiv X (χ.conj (χ.conj j)) r r := by
    have H := χ.involution_eq (σ.baseChange S X) j r r
    rw [(σ.baseChange S).apply_apply, χ.involution_eq, Fin.rev_rev] at H
    exact H
  by_contra h
  have H := he (χ.singleLinear j (1 : Matrix (Fin n) (Fin n) S))
  simp [Pi.single_eq_of_ne h] at H

/-- The tangent of the multiplier-one factor at `j` is its supported matrix minus its
involution image. -/
def SplitChart.factorTangent (j : J) : Matrix (Fin n) (Fin n) S →ₗ[S] (S ⊗[k] A) :=
  χ.singleLinear j - (σ.baseChange S).linear.comp (χ.singleLinear j)

@[simp] theorem SplitChart.factorTangent_apply (j : J) (M : Matrix (Fin n) (Fin n) S) :
    χ.factorTangent j M = χ.singleLinear j M - σ.baseChange S (χ.singleLinear j M) := rfl

/-- The factor tangent has multiplier differential zero. -/
theorem SplitChart.factorTangent_anti (j : J) (M : Matrix (Fin n) (Fin n) S) :
    σ.baseChange S (χ.factorTangent j M) = -χ.factorTangent j M := by
  rw [χ.factorTangent_apply, (σ.baseChange S).apply_sub', (σ.baseChange S).apply_apply, neg_sub]

/-- The multiplier equation of the selected matrix tangent. -/
theorem SplitChart.factorTangent_eqn (j : J) (M : Matrix (Fin n) (Fin n) S) :
    χ.factorTangent j M + σ.baseChange S (χ.factorTangent j M) = algebraMap S (S ⊗[k] A) 0 := by
  rw [χ.factorTangent_anti, add_neg_cancel, map_zero]

private theorem chart_invol_single (hn : 0 < n) (j l : J) (M : Matrix (Fin n) (Fin n) S) (a b : Fin n) :
    χ.equiv (σ.baseChange S (χ.singleLinear j M)) l a b =
      if l = χ.conj j then M (Fin.rev b) (Fin.rev a) else 0 := by
  rw [χ.involution_eq, χ.equiv_singleLinear]
  have hc : χ.conj l = j ↔ l = χ.conj j := by
    constructor
    · intro h
      exact ((χ.involutive_conj hn l).symm.trans (congrArg χ.conj h))
    · rintro rfl
      exact χ.involutive_conj hn j
  by_cases h : l = χ.conj j
  · rw [hc.mpr h, Pi.single_eq_same]
    simp [h]
  · simp [h, Pi.single_eq_of_ne (mt hc.mp h)]

private theorem chart_factorTangent (hn : 0 < n) (j l : J) (M : Matrix (Fin n) (Fin n) S)
    (a b : Fin n) :
    χ.equiv (χ.factorTangent j M) l a b =
      (Pi.single j M : J → Matrix (Fin n) (Fin n) S) l a b -
        (if l = χ.conj j then M (Fin.rev b) (Fin.rev a) else 0) := by
  simp only [χ.factorTangent_apply, map_sub, Pi.sub_apply, Matrix.sub_apply,
    χ.equiv_singleLinear, chart_invol_single χ hn]

private theorem factorTangent_sq_zero (hn : 0 < n) (j : J) (hj : χ.conj j ≠ j)
    (M : Matrix (Fin n) (Fin n) S) (hM : M * M = 0) :
    χ.factorTangent j M * χ.factorTangent j M = 0 := by
  let a := χ.singleLinear j M
  let b := σ.baseChange S a
  have haa : a * a = 0 := by
    apply χ.equiv.injective
    change χ.equiv (χ.singleLinear j M * χ.singleLinear j M) = χ.equiv 0
    rw [_root_.map_mul, χ.equiv_singleLinear, ← Pi.single_mul, hM, Pi.single_zero, map_zero]
  have hbb : b * b = 0 := by
    change σ.baseChange S a * σ.baseChange S a = 0
    rw [← (σ.baseChange S).apply_mul, haa, (σ.baseChange S).apply_zero]
  have horth : a * b = 0 ∧ b * a = 0 := by
    have hs (l : J) : χ.equiv a l = 0 ∨ χ.equiv b l = 0 := by
      by_cases hl : l = j
      · right
        ext r s
        exact (chart_invol_single χ hn j l M r s).trans (ite_eq_right (hl.trans_ne hj.symm))
      · left
        rw [show χ.equiv a = Pi.single j M from χ.equiv_singleLinear j M, Pi.single_eq_of_ne hl]
    constructor
    · apply χ.equiv.injective
      rw [_root_.map_mul, map_zero]
      funext l
      change χ.equiv a l * χ.equiv b l = 0
      rcases hs l with h | h <;> simp [h]
    · apply χ.equiv.injective
      rw [_root_.map_mul, map_zero]
      funext l
      change χ.equiv b l * χ.equiv a l = 0
      rcases hs l with h | h <;> simp [h]
  change (a - b) * (a - b) = 0
  simp only [sub_mul, mul_sub, haa, hbb, horth.1, horth.2, sub_zero]

private theorem factorPoint_unitriangular (hn : 0 < n) (j : J) (hj : χ.conj j ≠ j)
    {i l : Fin n} (hil : i < l) (t : S) (q : J) :
    let X := χ.factorTangent j (Matrix.single i l 1)
    let hX := χ.factorTangent_anti j (Matrix.single i l 1)
    let hXX := factorTangent_sq_zero χ hn j hj (Matrix.single i l 1)
      (Matrix.single_mul_single_of_ne (1 : S) i l i hil.ne.symm 1)
    let g := σ.squareZeroPoint X hX hXX t
    (χ.equiv (g.val.1 : S ⊗[k] A) q).BlockTriangular id ∧
      ∀ a, χ.equiv (g.val.1 : S ⊗[k] A) q a a = 1 := by
  intro X hX hXX g
  have hcoord (a b : Fin n) : χ.equiv (g.val.1 : S ⊗[k] A) q a b =
      (1 : Matrix (Fin n) (Fin n) S) a b + t * (χ.equiv X q a b) := by
    dsimp only [g]
    rw [squareZeroPoint_val, map_add, _root_.map_one, map_smul]
    rfl
  have hz (a b : Fin n) (hab : b ≤ a) : χ.equiv X q a b = 0 := by
    change χ.equiv (χ.factorTangent j (Matrix.single i l 1)) q a b = 0
    rw [chart_factorTangent χ hn]
    have h₁ : Matrix.single i l (1 : S) a b = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hab) hil
    have h₂ : Matrix.single i l (1 : S) (Fin.rev b) (Fin.rev a) = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨hi, hl⟩
      have hrev : Fin.rev a ≤ Fin.rev b := Fin.rev_le_rev.mpr hab
      exact (not_lt_of_ge (by simpa only [← hi, ← hl] using hrev)) hil
    by_cases hq : q = j <;> simp [hq, h₁, h₂]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · change b < a at hab
    rw [hcoord a b, hz a b hab.le]
    simp [hab.ne']
  · rw [hcoord, hz _ _ le_rfl]
    simp

/-- Differentiating the upper unitriangular fixed-vector condition kills every positive
root direction of a selected split factor. -/
theorem SplitChart.tangentDifferential_upper [Infinite S]
    (hn : 0 < n) (j : J) (hj : χ.conj j ≠ j) (v : S ⊗[k] W)
    (hv : ∀ g : σ.Points S, Points.multiplier σ S g = 1 →
      (∀ q, (χ.equiv (g.val.1 : S ⊗[k] A) q).BlockTriangular id ∧
        ∀ a, χ.equiv (g.val.1 : S ⊗[k] A) q a a = 1) → ρ.act S g v = v)
    {i l : Fin n} (hil : i < l) :
    ρ.tangentDifferential (χ.factorTangent j (Matrix.single i l 1)) 0
      (χ.factorTangent_eqn j _) v = 0 := by
  let X := χ.factorTangent j (Matrix.single i l 1)
  have hX := χ.factorTangent_anti j (Matrix.single i l 1)
  have hXX := factorTangent_sq_zero χ hn j hj (Matrix.single i l 1)
    (Matrix.single_mul_single_of_ne (1 : S) i l i hil.ne.symm 1)
  apply tangentDifferential_squareZero_apply_eq_zero ρ X hX hXX
  intro t
  exact hv (σ.squareZeroPoint X hX hXX t) rfl (factorPoint_unitriangular χ hn j hj hil t)

private def diagonalParameters (j : J) (i : Fin n) (u : Sˣ) (q : J) (a : Fin n) : Sˣ :=
  (if q = j then if a = i then u else 1 else 1) *
    (if q = χ.conj j then if a = Fin.rev i then u⁻¹ else 1 else 1)

private theorem diagonalParameters_prod (j : J) (i : Fin n) (u : Sˣ) (μ : J → Fin n → ℤ) :
    (∏ q, ∏ a, diagonalParameters χ j i u q a ^ μ q a) =
      u ^ (μ j i - μ (χ.conj j) (Fin.rev i)) := by
  classical
  simp only [diagonalParameters, mul_zpow, Finset.prod_mul_distrib]
  have ha (q : J) (r : Fin n) (z : Sˣ) : (∏ a, (if a = r then z else 1) ^ μ q a) = z ^ μ q r := by
    calc
      _ = ∏ a, if a = r then z ^ μ q a else 1 := by
        apply Finset.prod_congr rfl
        intro a _
        by_cases h : a = r <;> simp [h]
      _ = z ^ μ q r := Fintype.prod_ite_eq' r _
  have hb (q : J) (r : Fin n) (z : Sˣ) :
      (∏ q', ∏ a, (if q' = q then if a = r then z else 1 else 1) ^ μ q' a) = z ^ μ q r := by
    have hq (q' : J) : (∏ a, (if q' = q then if a = r then z else 1 else 1) ^ μ q' a) =
        if q' = q then z ^ μ q' r else 1 := by
      by_cases h : q' = q
      · simpa only [h, ite_true] using ha q r z
      · simp [h]
    simp_rw [hq]
    exact Fintype.prod_ite_eq' q _
  rw [hb, hb, inv_zpow, zpow_sub]

/-- Differentiating a torus weight gives its paired exponent on a diagonal matrix unit. -/
theorem SplitChart.tangentDifferential_diagonal [Infinite S]
    (hn : 0 < n) (j : J) (hj : χ.conj j ≠ j) (v : S ⊗[k] W) (μ : J → Fin n → ℤ) (m : ℤ)
    (hv : ∀ (g : σ.Points S) (t : J → Fin n → Sˣ),
      (∀ q, χ.equiv (g.val.1 : S ⊗[k] A) q = Matrix.diagonal (fun a => (t q a : S))) →
      ρ.act S g v = ((Points.multiplier σ S g)^m * ∏ q, ∏ a, t q a ^ μ q a : Sˣ) • v)
    (i : Fin n) :
    ρ.tangentDifferential (χ.factorTangent j (Matrix.single i i 1)) 0
      (χ.factorTangent_eqn j _) v = ((μ j i - μ (χ.conj j) (Fin.rev i) : ℤ) : S) • v := by
  let P := χ.singleLinear j (Matrix.single i i 1)
  have hP : P * P = P := by
    apply χ.equiv.injective
    rw [_root_.map_mul]
    simp only [P, χ.equiv_singleLinear, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  have hQ (q : J) : χ.equiv (σ.baseChange S P) q =
      (Pi.single (χ.conj j) (Matrix.single (Fin.rev i) (Fin.rev i) 1) : J → Matrix (Fin n) (Fin n) S) q := by
    ext a b
    rw [chart_invol_single χ hn]
    by_cases hq : q = χ.conj j
    · simp [hq, Matrix.single_apply, Fin.rev_eq_iff, and_comm]
    · simp [hq]
  have hc : Commute P (σ.baseChange S P) := by
    apply χ.equiv.injective
    rw [_root_.map_mul, _root_.map_mul]
    funext q
    change χ.equiv P q * χ.equiv (σ.baseChange S P) q =
      χ.equiv (σ.baseChange S P) q * χ.equiv P q
    rw [hQ, show χ.equiv P = Pi.single j (Matrix.single i i 1) by simp [P]]
    by_cases hq : q = j <;> simp [hq, hj.symm]
  apply tangentDifferential_pairedIdempotent ρ P hP hc
  intro u
  let g := σ.pairedIdempotentPoint P hP hc u
  have hs (q : J) : χ.equiv (g.val.1 : S ⊗[k] A) q =
      Matrix.diagonal (fun a => ((diagonalParameters χ j i u q a : Sˣ) : S)) := by
    change χ.equiv ((σ.pairedIdempotentPoint P hP hc u).val.1 : S ⊗[k] A) q = _
    rw [pairedIdempotentPoint_val, _root_.map_mul, map_add, map_add, _root_.map_one, map_smul, map_smul]
    change (1 + ((u : S) - 1) • χ.equiv P q) *
      (1 + ((↑u⁻¹ : S) - 1) • χ.equiv (σ.baseChange S P) q) = _
    have hd (a : Fin n) (z : S) : 1 + (z - 1) • Matrix.single a a (1 : S) =
        Matrix.diagonal (fun b => if b = a then z else 1) := by
      ext b c
      by_cases hbc : b = c
      · subst c
        by_cases hba : b = a
        · subst b
          simp
        · simp [Matrix.single_apply, hba, Ne.symm hba]
      · have hne : ¬(a = b ∧ a = c) := fun h => hbc (h.1.symm.trans h.2)
        simp [hbc, hne]
    have hsingle (q' : J) (a : Fin n) (z : Sˣ) :
        1 + ((z : S) - 1) • (Pi.single q' (Matrix.single a a 1) : J → Matrix (Fin n) (Fin n) S) q =
          Matrix.diagonal (fun b => ((if q = q' then if b = a then z else 1 else 1 : Sˣ) : S)) := by
      by_cases hq : q = q'
      · subst q'
        simp only [Pi.single_eq_same, ite_true, hd]
        congr 1
        funext b
        by_cases h : b = a <;> simp [h]
      · simp [hq]
    rw [show χ.equiv P q = (Pi.single j (Matrix.single i i 1) : J → Matrix (Fin n) (Fin n) S) q by simp [P], hQ,
      hsingle, hsingle, Matrix.diagonal_mul_diagonal] <;> rfl
  have H := hv g (diagonalParameters χ j i u) hs
  rw [pairedIdempotentPoint_multiplier, one_zpow, one_mul, diagonalParameters_prod] at H
  exact H

end Langlands.Shimura.AlgebraInvolution
