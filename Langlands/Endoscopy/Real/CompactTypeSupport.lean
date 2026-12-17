import Langlands.Endoscopy.Real.CompactExtremalRestriction
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Compact types of the principal series and the extremal coefficient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open Module

variable {n : ℕ}

/-! ## Positive roots and Kostant's partition function -/

/-- The positive root `e_i - e_j` of `U(n)` attached to `i < j`. -/
def rootVector (p : Root n) : Weight n :=
  fun l => (if l = p.val.1 then 1 else 0) - (if l = p.val.2 then 1 else 0)

/-- The sum of the positive roots with multiplicities `c`. -/
def rootCombination (c : Root n → ℕ) : Weight n :=
  ∑ p, (c p : ℤ) • rootVector p

/-- Kostant's partition function: the number of ways of writing `ν` as a sum of
    positive roots. -/
def partitionCount (ν : Weight n) : ℕ :=
  Nat.card {c : Root n → ℕ // rootCombination c = ν}

/-- Kostant's multiplicity formula for the multiplicity of the weight `μ` in the
    irreducible representation of `U(n)` of highest weight `k`. -/
def kostantMultiplicity (k μ : Weight n) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
    (partitionCount (fun i => (k + rho n) (σ i) - (μ + rho n) i) : ℤ)

/-- The sum of the absolute values of the entries. -/
def size (v : Weight n) : ℕ := ∑ i, (v i).natAbs

lemma sum_mul_rootCombination (w : Weight n) (c : Root n → ℕ) :
    ∑ i, w i * rootCombination c i = ∑ p : Root n, (c p : ℤ) * (w p.val.1 - w p.val.2) := by
  simp only [rootCombination, rootVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_sub, Finset.sum_sub_distrib]
  ring

lemma rho_sub_pos (p : Root n) : 0 < rho n p.val.1 - rho n p.val.2 :=
  sub_pos.mpr (rho_strictAnti n p.property)

lemma rho_nonneg (i : Fin n) : 0 ≤ rho n i := by
  simp only [rho]; have := i.isLt; omega

lemma rho_le (i : Fin n) : rho n i ≤ n := by
  simp only [rho]; omega

/-! ## Dominance -/

lemma Dominates.trans {u v w : Weight n} (h₁ : Dominates u v) (h₂ : Dominates v w) :
    Dominates u w :=
  fun x hx => (h₂ x hx).trans (h₁ x hx)

lemma Dominates.of_add {k m r : Weight n} (h : Dominates (k + r) (m + r)) : Dominates k m := by
  intro w hw
  have := h w hw
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at this
  linarith

lemma dominates_add_rootCombination (v : Weight n) (c : Root n → ℕ) :
    Dominates (v + rootCombination c) v := by
  intro w hw
  have h : 0 ≤ ∑ i, w i * rootCombination c i := by
    rw [sum_mul_rootCombination]
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hw p.property.le))
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  linarith

/-- The rearrangement inequality: a dominant weight dominates its Weyl conjugates. -/
lemma dominates_comp_perm {v : Weight n} (hv : Antitone v) (σ : Equiv.Perm (Fin n)) :
    Dominates v (fun i => v (σ i)) :=
  fun _ hw => (hw.monovary hv).sum_mul_comp_perm_le_sum_mul

/-- Nonzero Kostant multiplicity forces dominance. -/
theorem dominates_of_kostantMultiplicity_ne_zero {k m : Weight n} (hk : Antitone k)
    (h : kostantMultiplicity k m ≠ 0) : Dominates k m := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hP : partitionCount (fun i => (k + rho n) (σ i) - (m + rho n) i) ≠ 0 := by
    intro h0; apply hσ; rw [h0]; simp
  obtain ⟨⟨c, hc⟩⟩ := (Nat.card_ne_zero.mp hP).1
  have hkρ : Antitone (k + rho n) := hk.add (rho_strictAnti n).antitone
  have e : (fun i => (k + rho n) (σ i)) = (m + rho n) + rootCombination c := by
    funext i
    have := congrFun hc i
    simp only [Pi.add_apply] at this ⊢
    linarith
  have h₁ : Dominates (fun i => (k + rho n) (σ i)) (m + rho n) :=
    e ▸ dominates_add_rootCombination _ c
  exact ((dominates_comp_perm hkρ σ).trans h₁).of_add

/-- A combination of positive roots equal to `v ∘ σ - v` for a strictly
    antitone `v` is trivial, and so is `σ`. -/
lemma rootCombination_eq_comp_perm_sub {v : Weight n} (hv : StrictAnti v)
    {σ : Equiv.Perm (Fin n)} {c : Root n → ℕ}
    (hc : rootCombination c = fun i => v (σ i) - v i) : c = 0 ∧ σ = 1 := by
  have hpair := sum_mul_rootCombination (rho n) c
  rw [hc] at hpair
  have hle : ∑ i, rho n i * v (σ i) ≤ ∑ i, rho n i * v i :=
    ((rho_strictAnti n).antitone.monovary hv.antitone).sum_mul_comp_perm_le_sum_mul
  have hnn : ∀ p ∈ (Finset.univ : Finset (Root n)),
      0 ≤ (c p : ℤ) * (rho n p.val.1 - rho n p.val.2) :=
    fun p _ => mul_nonneg (Nat.cast_nonneg _) (rho_sub_pos p).le
  have hsum : ∑ p : Root n, (c p : ℤ) * (rho n p.val.1 - rho n p.val.2) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    rw [← hpair]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hc0 : c = 0 := by
    funext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum p (Finset.mem_univ _)
    rcases mul_eq_zero.mp hp with h | h
    · exact_mod_cast h
    · exact absurd h (rho_sub_pos p).ne'
  refine ⟨hc0, ?_⟩
  have hz : rootCombination c = 0 := by simp [rootCombination, hc0]
  have hvσ : ∀ i, v (σ i) = v i := by
    intro i
    have := congrFun (hc.symm.trans hz) i
    simpa [sub_eq_zero] using this
  exact Equiv.ext fun i => hv.injective (hvσ i)

lemma partitionCount_zero : partitionCount (0 : Weight n) = 1 := by
  rw [partitionCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, by simp [rootCombination]⟩⟩⟩
  have key : ∀ c : Root n → ℕ, rootCombination c = 0 → c = 0 := fun c hc =>
    (rootCombination_eq_comp_perm_sub (rho_strictAnti n) (σ := 1)
      (hc.trans (by funext i; simp))).1
  rw [key _ a.2, key _ b.2]

/-- Multiplicity one of the extremal weight. -/
theorem kostantMultiplicity_self {k : Weight n} (hk : Antitone k) :
    kostantMultiplicity k k = 1 := by
  have hv : StrictAnti (k + rho n) := hk.add_strictAnti (rho_strictAnti n)
  rw [kostantMultiplicity, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have : (fun i => (k + rho n) ((1 : Equiv.Perm (Fin n)) i) - (k + rho n) i) = 0 := by
      funext i; simp
    rw [this, partitionCount_zero]
    simp
  · intro σ _ hσ
    have : partitionCount (fun i => (k + rho n) (σ i) - (k + rho n) i) = 0 := by
      rw [partitionCount, Nat.card_eq_zero]
      left
      exact ⟨fun ⟨c, hc⟩ => hσ (rootCombination_eq_comp_perm_sub hv hc).2⟩
    rw [this]
    simp
  · simp

/-! ## Polynomial growth of the multiplicities -/

lemma le_of_rootCombination_eq {c : Root n → ℕ} {ν : Weight n} (hc : rootCombination c = ν)
    (p : Root n) : c p ≤ n * size ν := by
  have hnn : ∀ q ∈ (Finset.univ : Finset (Root n)),
      0 ≤ (c q : ℤ) * (rho n q.val.1 - rho n q.val.2) :=
    fun q _ => mul_nonneg (Nat.cast_nonneg _) (rho_sub_pos q).le
  have h₁ : (c p : ℤ) ≤ ∑ q : Root n, (c q : ℤ) * (rho n q.val.1 - rho n q.val.2) :=
    calc (c p : ℤ) ≤ (c p : ℤ) * (rho n p.val.1 - rho n p.val.2) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (rho_sub_pos p)
      _ ≤ _ := Finset.single_le_sum
          (f := fun q : Root n => (c q : ℤ) * (rho n q.val.1 - rho n q.val.2)) hnn
          (Finset.mem_univ p)
  rw [← sum_mul_rootCombination, hc] at h₁
  have h₂ : ∑ i, rho n i * ν i ≤ ∑ i, (n : ℤ) * |ν i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc rho n i * ν i ≤ rho n i * |ν i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (rho_nonneg i)
      _ ≤ n * |ν i| := mul_le_mul_of_nonneg_right (rho_le i) (abs_nonneg _)
  have h₃ : ((n * size ν : ℕ) : ℤ) = ∑ i, (n : ℤ) * |ν i| := by
    simp [size, Finset.mul_sum]
  have : (c p : ℤ) ≤ ((n * size ν : ℕ) : ℤ) := by rw [h₃]; linarith
  exact_mod_cast this

lemma partitionCount_le (ν : Weight n) :
    partitionCount ν ≤ (n * size ν + 1) ^ Fintype.card (Root n) := by
  let f : {c : Root n → ℕ // rootCombination c = ν} → (Root n → Fin (n * size ν + 1)) :=
    fun c p => ⟨c.1 p, Nat.lt_succ_of_le (le_of_rootCombination_eq c.2 p)⟩
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    funext p
    exact congrArg Fin.val (congrFun h p)
  calc partitionCount ν ≤ Nat.card (Root n → Fin (n * size ν + 1)) :=
        Nat.card_le_card_of_injective f hf
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma size_sub (u v : Weight n) : size (fun i => u i - v i) ≤ size u + size v := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _

lemma size_add (u v : Weight n) : size (u + v) ≤ size u + size v := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

lemma size_comp_perm (v : Weight n) (σ : Equiv.Perm (Fin n)) :
    size (fun i => v (σ i)) = size v :=
  Equiv.sum_comp σ (fun i => (v i).natAbs)

/-- The constant in the growth bound of the multiplicities. -/
def growthConstant (m : Weight n) : ℕ :=
  n.factorial * (n * (size m + 2 * size (rho n)) + n + 1) ^ Fintype.card (Root n)

lemma kostantMultiplicity_le (k m : Weight n) :
    kostantMultiplicity k m ≤
      ((growthConstant m * (1 + size k) ^ Fintype.card (Root n) : ℕ) : ℤ) := by
  set B : ℕ := (n * (size m + 2 * size (rho n)) + n + 1) * (1 + size k)
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      partitionCount (fun i => (k + rho n) (σ i) - (m + rho n) i) ≤ B ^ Fintype.card (Root n) := by
    intro σ
    refine (partitionCount_le _).trans (Nat.pow_le_pow_left ?_ _)
    have hs : size (fun i => (k + rho n) (σ i) - (m + rho n) i) ≤
        size k + (size m + 2 * size (rho n)) := by
      have h1 := size_sub (fun i => (k + rho n) (σ i)) (m + rho n)
      rw [size_comp_perm] at h1
      have h2 := size_add k (rho n)
      have h3 := size_add m (rho n)
      omega
    have : n * size (fun i => (k + rho n) (σ i) - (m + rho n) i) ≤
        n * (size k + (size m + 2 * size (rho n))) := Nat.mul_le_mul_left _ hs
    have hB : B = n * (size k + (size m + 2 * size (rho n))) + 1 +
        (n + n * (size m + 2 * size (rho n)) * size k + size k) := by
      simp only [B]; ring
    rw [hB]
    exact (Nat.add_le_add_right this 1).trans (Nat.le_add_right _ _)
  calc kostantMultiplicity k m
      ≤ ∑ _σ : Equiv.Perm (Fin n), ((B ^ Fintype.card (Root n) : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hP := hterm σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp only [h, Units.val_one, one_mul]; exact_mod_cast hP
        · simp only [h, Units.val_neg, Units.val_one, neg_mul, one_mul]
          have : (0 : ℤ) ≤ B ^ Fintype.card (Root n) := by positivity
          linarith [(Nat.cast_nonneg (partitionCount
            (fun i => (k + rho n) (σ i) - (m + rho n) i)) : (0 : ℤ) ≤ _)]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, growthConstant, B, mul_pow]
        push_cast
        ring

/-! ## Multiplicity spaces and the induced operators -/

/-- An endomorphism whose square is a scalar of modulus one has trace bounded by
    the dimension. -/
theorem norm_trace_le_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : V →ₗ[ℂ] V) (ε : ℂ) (hε : ‖ε‖ = 1) (hS : S * S = ε • 1) :
    ‖LinearMap.trace ℂ V S‖ ≤ finrank ℂ V := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ε two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [← hs] at hε
    simp at hε
  have hsn : ‖s‖ = 1 := by
    have h := congrArg norm hs
    rw [norm_pow, hε] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hSv : ∀ v, S (S v) = s ^ 2 • v := fun v => by
    have := congrArg (fun f : Module.End ℂ V => f v) hS
    simpa [hs] using this
  set P : Module.End ℂ V := (2 : ℂ)⁻¹ • (1 + s⁻¹ • S)
  set Q : Module.End ℂ V := (2 : ℂ)⁻¹ • (1 - s⁻¹ • S)
  have hP : IsIdempotentElem P := by
    unfold IsIdempotentElem
    ext v
    simp only [P, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, map_add, map_smul, hSv]
    match_scalars <;> field_simp <;> ring
  have hQ : IsIdempotentElem Q := by
    unfold IsIdempotentElem
    ext v
    simp only [Q, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_sub, map_smul, hSv]
    match_scalars <;> field_simp <;> ring
  have hPQ : P + Q = 1 := by
    ext v
    simp only [P, Q, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply]
    match_scalars <;> ring
  have hSPQ : S = s • (P - Q) := by
    ext v
    simp only [P, Q, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.one_apply]
    match_scalars <;> field_simp <;> ring
  have trP := (LinearMap.IsIdempotentElem.isProj_range P hP).trace
  have trQ := (LinearMap.IsIdempotentElem.isProj_range Q hQ).trace
  have hsum : finrank ℂ (LinearMap.range P) + finrank ℂ (LinearMap.range Q) = finrank ℂ V := by
    have := congrArg (LinearMap.trace ℂ V) hPQ
    rw [map_add, trP, trQ, LinearMap.trace_one] at this
    exact_mod_cast this
  rw [hSPQ, map_smul, map_sub, trP, trQ, smul_eq_mul, norm_mul, hsn, one_mul]
  calc ‖(finrank ℂ (LinearMap.range P) : ℂ) - finrank ℂ (LinearMap.range Q)‖
      ≤ ‖(finrank ℂ (LinearMap.range P) : ℂ)‖ + ‖(finrank ℂ (LinearMap.range Q) : ℂ)‖ :=
        norm_sub_le _ _
    _ = finrank ℂ V := by
        simp only [Complex.norm_natCast]
        exact_mod_cast hsum

/-- On a line every endomorphism is a scalar, equal to its trace. -/
theorem eq_trace_smul_one_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : V →ₗ[ℂ] V) (h : finrank ℂ V = 1) :
    S = LinearMap.trace ℂ V S • 1 := by
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).mp (by omega)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h (S v)
  have hS : S = c • 1 := by
    ext w
    obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h w
    simp only [map_smul, ← hc, LinearMap.smul_apply, Module.End.one_apply]
  have htr : LinearMap.trace ℂ V S = c := by
    rw [hS, map_smul, LinearMap.trace_one, h]
    simp
  rw [htr]
  exact hS

variable {V : {k : Weight n // Antitone k} → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]

/-- The coefficient of the character of the compact type of highest weight `k`:
    the trace of the induced operator on its multiplicity space. -/
def typeCoefficient (S : ∀ k, V k →ₗ[ℂ] V k) (k : Weight n) : ℂ :=
  if h : Antitone k then LinearMap.trace ℂ (V ⟨k, h⟩) (S ⟨k, h⟩) else 0

theorem typeCoefficient_supported {m : Weight n} (S : ∀ k, V k →ₗ[ℂ] V k)
    (hdim : ∀ k, (finrank ℂ (V k) : ℤ) = kostantMultiplicity k.1 m) :
    Supported m (typeCoefficient S) := by
  intro k hk
  by_cases h : Antitone k
  · refine ⟨h, dominates_of_kostantMultiplicity_ne_zero h ?_⟩
    rw [← hdim ⟨k, h⟩]
    intro h0
    apply hk
    have : finrank ℂ (V ⟨k, h⟩) = 0 := by exact_mod_cast h0
    have hS : S ⟨k, h⟩ = 0 := by
      have := Module.finrank_zero_iff.mp this
      exact Subsingleton.elim _ _
    simp [typeCoefficient, h, hS]
  · simp [typeCoefficient, h] at hk

theorem typeCoefficient_growth {m : Weight n} (S : ∀ k, V k →ₗ[ℂ] V k)
    (hdim : ∀ k, (finrank ℂ (V k) : ℤ) = kostantMultiplicity k.1 m)
    (hsq : ∀ k, ∃ ε : ℂ, ‖ε‖ = 1 ∧ S k * S k = ε • 1) :
    Growth (typeCoefficient S) := by
  refine ⟨growthConstant m, Nat.cast_nonneg _, fun k => ?_⟩
  have hsize : ((1 + size k : ℕ) : ℝ) = 1 + ∑ i, |(k i : ℝ)| := by
    simp [size, Nat.cast_natAbs]
  by_cases h : Antitone k
  · obtain ⟨ε, hε, hS⟩ := hsq ⟨k, h⟩
    have h₁ := norm_trace_le_finrank (S ⟨k, h⟩) ε hε hS
    have h₂ : ((finrank ℂ (V ⟨k, h⟩) : ℤ) : ℝ) ≤
        ((growthConstant m * (1 + size k) ^ Fintype.card (Root n) : ℕ) : ℝ) := by
      rw [hdim ⟨k, h⟩]
      exact_mod_cast kostantMultiplicity_le k m
    simp only [typeCoefficient, h, dite_true]
    rw [← hsize]
    push_cast at h₂ ⊢
    linarith
  · simp only [typeCoefficient, h, dite_false, norm_zero]
    positivity

/-- On the type of the extremal weight `m` the operator is a scalar `b`, and the
    coefficient is `b`. -/
theorem typeCoefficient_extremal {m : Weight n} (hm : Antitone m) (S : ∀ k, V k →ₗ[ℂ] V k)
    (hdim : ∀ k, (finrank ℂ (V k) : ℤ) = kostantMultiplicity k.1 m) :
    ∃ b : ℂ, S ⟨m, hm⟩ = b • 1 ∧ typeCoefficient S m = b := by
  have h1 : finrank ℂ (V ⟨m, hm⟩) = 1 := by
    have := hdim ⟨m, hm⟩
    rw [kostantMultiplicity_self hm] at this
    exact_mod_cast this
  refine ⟨_, eq_trace_smul_one_of_finrank_eq_one _ h1, ?_⟩
  simp [typeCoefficient, hm]

/-- The spectral input to the extremal comparison: the coefficients are
    supported on types dominating `m`, grow polynomially, and the extremal
    spectral coefficient is the scalar by which the operator acts on the
    type of highest weight `m`. -/
theorem typeCoefficient_extremal_spectral {m : Weight n} {L : ℕ} (hsep : Separated m L)
    (S : ∀ k, V k →ₗ[ℂ] V k)
    (hdim : ∀ k, (finrank ℂ (V k) : ℤ) = kostantMultiplicity k.1 m)
    (hsq : ∀ k, ∃ ε : ℂ, ‖ε‖ = 1 ∧ S k * S k = ε • 1) :
    Supported m (typeCoefficient S) ∧ Growth (typeCoefficient S) ∧
      ∃ b : ℂ, S ⟨m, hsep.strictAnti.antitone⟩ = b • 1 ∧ typeCoefficient S m = b ∧
        spectralCoeff L (typeCoefficient S) (m + rho n) = b := by
  have hsupp := typeCoefficient_supported S hdim
  obtain ⟨b, hb, hb'⟩ := typeCoefficient_extremal hsep.strictAnti.antitone S hdim
  exact ⟨hsupp, typeCoefficient_growth S hdim hsq, b, hb, hb',
    ((coefficients hsep _ hsupp).1).trans hb'⟩

/-! ## The normalized twisted intertwiner on the compact group -/

/-- If `T` intertwines `π ∘ θ` with `π`, the operator `π(J⁻¹) T` commutes with
    `π(g)` for every `g` with `θ(J⁻¹ g J) = g` commuting with `J²`. -/
theorem commute_inv_mul_intertwiner {G M : Type*} [Group G] [Monoid M] (π : G →* M)
    (θ : G → G) (T : M) (hT : ∀ h, T * π (θ h) = π h * T) {J g : G}
    (hθ : θ (J⁻¹ * g * J) = g) (hJ : Commute (J * J) g) :
    Commute (π J⁻¹ * T) (π g) := by
  have key : J⁻¹ * (J⁻¹ * g * J) = g * J⁻¹ := by
    refine eq_mul_inv_iff_mul_eq.mpr ?_
    have := hJ.eq
    calc J⁻¹ * (J⁻¹ * g * J) * J = (J * J)⁻¹ * (g * (J * J)) := by group
      _ = (J * J)⁻¹ * (J * J * g) := by rw [this]
      _ = g := by group
  show π J⁻¹ * T * π g = π g * (π J⁻¹ * T)
  calc π J⁻¹ * T * π g = π J⁻¹ * (T * π (θ (J⁻¹ * g * J))) := by rw [hθ, mul_assoc]
    _ = π (J⁻¹ * (J⁻¹ * g * J)) * T := by rw [hT, ← mul_assoc, ← map_mul]
    _ = π g * (π J⁻¹ * T) := by rw [key, map_mul, mul_assoc]

/-- The square of `π(J⁻¹) T` when `θ` fixes `J⁻¹`. -/
theorem inv_mul_intertwiner_sq {G M : Type*} [Group G] [Monoid M] (π : G →* M)
    (θ : G → G) (T : M) (hT : ∀ h, T * π (θ h) = π h * T) {J : G} (hθ : θ J⁻¹ = J⁻¹) :
    (π J⁻¹ * T) * (π J⁻¹ * T) = π (J⁻¹ * J⁻¹) * (T * T) := by
  have h := hT J⁻¹
  rw [hθ] at h
  calc π J⁻¹ * T * (π J⁻¹ * T) = π J⁻¹ * (T * π J⁻¹) * T := by simp only [mul_assoc]
    _ = π J⁻¹ * (π J⁻¹ * T) * T := by rw [h]
    _ = π (J⁻¹ * J⁻¹) * (T * T) := by simp only [map_mul, mul_assoc]

end Langlands.Endoscopy.Real.CompactExtremal
