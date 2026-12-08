import Langlands.Covering.KazhdanPatterson.KPComplexJacquetUnipotentPolynomials

/-!
# Reaching every polynomial weight by induction on the weight

An abstract induction: a class of parameter families of polynomial functions on the coordinates
of the upper unipotent group that contains the constants, is closed under sums and admissible
scalar multiples, and is stable under the passage `m ↦ Q_{kb} m - D_{bk} m` for matrices `Q`
satisfying `n̂ Q = μ n̂ + c f n̂` row by row, contains every polynomial function. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ} {S : Type*}

/-- The hypotheses of the weight induction. -/
structure KazhdanData (r : ℕ) (S : Type*) where
  /-- The class of families. -/
  R : Set (S → PolyFun r)
  /-- The admissible scalar coefficients. -/
  Good : (S → ℂ) → Prop
  good_const : ∀ a : ℂ, Good fun _ => a
  zero_mem : (fun _ => 0) ∈ R
  one_mem : (fun _ => 1) ∈ R
  add_mem : ∀ f g, f ∈ R → g ∈ R → f + g ∈ R
  smul_mem : ∀ c : S → ℂ, Good c → ∀ f ∈ R, (fun s => c s • f s) ∈ R
  /-- The matrices `Q`. -/
  Q : Bool → S → Matrix (Fin r) (Fin r) (PolyFun r)
  isWMat_Q : ∀ ε s, IsWMat 1 (Q ε s)
  μ : Bool → Fin r → S → ℂ
  good_μ : ∀ ε a, Good (μ ε a)
  c : Bool → ℂ
  c_ne_zero : ∀ ε, c ε ≠ 0
  row : ∀ (ε : Bool) (s : S) (a a' b : Fin r), (a' : ℕ) + 1 = a →
    ∑ k, nHat ε a k * Q ε s k b = μ ε a s • nHat ε a b + c ε • nHat ε a' b
  /-- The correction terms. -/
  D : Bool → Fin r → Fin r → PolyFun r → PolyFun r
  D_mem : ∀ ε (b k : Fin r) (W : ℤ) (m : PolyFun r), m ∈ wS r W →
    D ε b k m ∈ wS r (W + ((b : ℤ) - k))
  step : ∀ ε (k b : Fin r) (m : PolyFun r), m ∈ polySpace (coordHt (r := r)) →
    (fun _ => m) ∈ R → (fun s => Q ε s k b * m - D ε b k m) ∈ R

namespace KazhdanData

variable (K : KazhdanData r S)

theorem sum_mem {ι : Type*} (t : Finset ι) (f : ι → S → PolyFun r) (hf : ∀ i ∈ t, f i ∈ K.R) :
    (∑ i ∈ t, f i) ∈ K.R := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have : (∑ i ∈ (∅ : Finset ι), f i) = fun _ => 0 := by funext s; simp
    rw [this]; exact K.zero_mem
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact K.add_mem _ _ (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem const_smul_mem (a : ℂ) {f : S → PolyFun r} (hf : f ∈ K.R) : (fun s => a • f s) ∈ K.R :=
  K.smul_mem (fun _ => a) (K.good_const a) f hf

theorem sub_mem {f g : S → PolyFun r} (hf : f ∈ K.R) (hg : g ∈ K.R) : f - g ∈ K.R := by
  have h := K.add_mem _ _ hf (K.const_smul_mem (-1) hg)
  convert h using 1
  funext s
  simp [sub_eq_add_neg]

/-- The statement for the weight `W`: every function of weight at most `W` gives a constant
family of the class. -/
def ReachesWeight (W : ℤ) : Prop := ∀ m ∈ wS r W, (fun _ : S => m) ∈ K.R

theorem reachesWeight_of_neg {W : ℤ} (hW : W < 0) : K.ReachesWeight W := by
  intro m hm
  rw [eq_zero_of_mem_weightSpace _ hW hm]
  exact K.zero_mem

theorem mem_of_mem_wS {W : ℤ} (hW : K.ReachesWeight W) {m : PolyFun r} (hm : m ∈ wS r W) :
    (fun _ : S => m) ∈ K.R := hW m hm

/-- The diagonal step at a fixed weight, by descending induction on the column. -/
theorem inner (W : ℤ) (IH : K.ReachesWeight (W - 1)) :
    ∀ (n : ℕ) (b' : Fin r), r - 1 - (b' : ℕ) = n → ∀ (a' : Fin r), a' < b' → ∀ ε (m : PolyFun r),
      m ∈ wS r (W - ((b' : ℤ) - a')) → (fun _ : S => nHat ε a' b' * m) ∈ K.R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro b' hn a' hab ε m hm
  have hab₀ : (a' : ℕ) < b' := hab
  have hb'lt := b'.isLt
  have ha_lt : (a' : ℕ) + 1 < r := by omega
  set a : Fin r := ⟨(a' : ℕ) + 1, ha_lt⟩ with ha_def
  have ha_val : (a : ℕ) = a' + 1 := rfl
  -- the terms of the row identity
  have hterm : ∀ k : Fin r, (fun s => nHat ε a k * (K.Q ε s k b' * m)) ∈ K.R := by
    intro k
    by_cases hka : k < a
    · have : (fun s => nHat ε a k * (K.Q ε s k b' * m)) = fun _ => 0 := by
        funext s; rw [nHat_apply_of_gt ε hka, zero_mul]
      rw [this]; exact K.zero_mem
    by_cases hkb : (b' : ℕ) + 1 < k
    · have : (fun s => nHat ε a k * (K.Q ε s k b' * m)) = fun _ => 0 := by
        funext s
        rw [(K.isWMat_Q ε s).apply_eq_zero (by push_cast; omega), zero_mul, mul_zero]
      rw [this]; exact K.zero_mem
    have hka' : (a : ℕ) ≤ k := not_lt.mp hka
    have hkb' : (k : ℕ) ≤ b' + 1 := not_lt.mp hkb
    -- the auxiliary function `m_k`
    set mk := nHat ε a k * m with hmk
    have hmk_wt : mk ∈ wS r (W - ((b' : ℤ) + 1 - k)) := by
      have h := mul_mem_weightSpace _ (isWMat_nHat ε a k) hm
      convert h using 2
      rw [ha_val]; push_cast; ring
    have hmk_R : (fun _ : S => mk) ∈ K.R := by
      rcases Nat.lt_or_ge (k : ℕ) (b' + 1) with hlt | hge
      · exact IH mk (weightSpace_mono _ (by omega) hmk_wt)
      · have hk_eq : (k : ℕ) = b' + 1 := le_antisymm hkb' hge
        have hak : a < k := by
          rw [Fin.lt_def, ha_val, hk_eq]; omega
        refine ihn (r - 1 - k) (by omega) k rfl a hak ε m ?_
        convert hm using 2
        rw [ha_val, hk_eq]; push_cast; ring
    have hstep := K.step ε k b' mk (mem_polySpace_of_mem _ hmk_wt) hmk_R
    have hD : (fun _ : S => K.D ε b' k mk) ∈ K.R := by
      apply IH
      have h := K.D_mem ε b' k _ mk hmk_wt
      convert h using 2
      ring
    have h := K.add_mem _ _ hstep hD
    convert h using 1
    funext s
    simp only [Pi.add_apply, hmk]
    ring
  have hsum := K.sum_mem Finset.univ (fun k => fun s => nHat ε a k * (K.Q ε s k b' * m))
    (fun k _ => hterm k)
  have hμ : (fun s => K.μ ε a s • (nHat ε a b' * m)) ∈ K.R := by
    apply K.smul_mem _ (K.good_μ ε a)
    apply IH
    have h := mul_mem_weightSpace _ (isWMat_nHat ε a b') hm
    convert h using 2
    rw [ha_val]; push_cast; ring
  have hfin := K.const_smul_mem (K.c ε)⁻¹ (K.sub_mem hsum hμ)
  convert hfin using 1
  funext s
  have hrow := K.row ε s a a' b' rfl
  have hrow' : ∑ k, nHat ε a k * (K.Q ε s k b' * m) =
      K.μ ε a s • (nHat ε a b' * m) + K.c ε • (nHat ε a' b' * m) := by
    have := congrArg (fun z => z * m) hrow
    simp only [Finset.sum_mul, add_mul, smul_mul_assoc, mul_assoc] at this
    exact this
  simp only [Pi.sub_apply, Finset.sum_apply, hrow', add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (K.c_ne_zero ε), one_smul]

/-- Every function of weight at most `W` gives a constant family of the class. -/
theorem reachesWeight : ∀ W : ℕ, K.ReachesWeight W := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ihW =>
  have IH : K.ReachesWeight ((W : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos W with h | h
    · exact K.reachesWeight_of_neg (by subst h; norm_num)
    · have := ihW (W - 1) (by omega)
      convert this using 2
      push_cast [Nat.cast_sub h]; ring
  intro m hm
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    cases l with
    | nil => simpa [monoFun] using K.one_mem
    | cons q l' =>
      obtain ⟨p, ε⟩ := q
      obtain ⟨⟨a', b'⟩, hp⟩ := p
      have hab : a' < b' := (isInversionRoot_revPerm_iff a' b').1 hp
      have hmono : monoFun ((⟨(a', b'), hp⟩, ε) :: l') = nHat ε a' b' * monoFun l' := by
        rw [nHat_apply_of_lt ε hab]
        simp [monoFun, coordAt]
      rw [hmono]
      refine K.inner W IH _ b' rfl a' hab ε _ (monoFun_mem _ l' ?_)
      have hw : (monoWeight (coordHt (r := r)) ((⟨(a', b'), hp⟩, ε) :: l') : ℤ) =
          ((b' : ℤ) - a') + monoWeight (coordHt (r := r)) l' := by
        have := coordHt_coordAt a' b' hab
        simp only [monoWeight, List.map_cons, List.sum_cons] at hl ⊢
        push_cast
        rw [← this]
        rfl
      linarith
  | zero => exact K.zero_mem
  | add f g _ _ hf hg => exact K.add_mem _ _ hf hg
  | smul a f _ hf => exact K.const_smul_mem a hf

/-- Every polynomial function gives a constant family of the class. -/
theorem mem_of_mem_polySpace {m : PolyFun r} (hm : m ∈ polySpace (coordHt (r := r))) :
    (fun _ : S => m) ∈ K.R := by
  obtain ⟨W, hW⟩ := exists_weight_of_mem_polySpace _ hm
  exact K.reachesWeight W m hW

end KazhdanData

end Langlands.KazhdanPatterson.WeightedPolynomial
