import Langlands.Shimura.Unitary.AntidiagonalCartan
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Iwasawa decomposition for the standard antidiagonal form over a valued field

Let `F` be a field with a valuation `v`, `c` an involution of `F` preserving the valuation
ring, and `X ↦ X^*` the antidiagonal adjoint `X^*_{ij} = c (X_{rev j, rev i})` on `n × n`
matrices (`AntidiagonalCartan.adjoint Fin.revPerm c`). The theorem `antidiagonalIwasawa`
proves that every similitude `X` (`X X^* = μ`, `μ ≠ 0`) can be made upper triangular by
right multiplication with an integral isometry: `X B` is upper triangular for some integral
`B` with `B B^* = 1`.

The proof uses the integral isometries and isotropic vector lemmas of `AntidiagonalCartan`.
-/

noncomputable section

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura.AntidiagonalIwasawa

open AntidiagonalCartan

variable {F Γ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable [Fintype ι] [DecidableEq ι]
variable {r : Equiv.Perm ι} {c : F →+* F} {v : Valuation F Γ}

section Form

omit [Fintype ι] in
/-- The entries of the permutation matrix of `e⁻¹`. -/
theorem permMatrix_inv_apply (e : Equiv.Perm ι) (i j : ι) :
    (e⁻¹).permMatrix F i j = if i = e j then 1 else 0 := by
  simp [Equiv.eq_symm_apply, eq_comm]

end Form

section Iwasawa

variable {n : ℕ}

/-- `Thr t Y`: the entries of `Y` in rows after `t` and columns up to `t` vanish. -/
def Thr (t : ℕ) (Y : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, (j : ℕ) ≤ t → t < (i : ℕ) → Y i j = 0

theorem Thr.mul {t : ℕ} {X Y : Matrix (Fin n) (Fin n) F} (hX : Thr t X) (hY : Thr t Y) :
    Thr t (X * Y) := by
  intro i j hj hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) ≤ t
  · rw [hX i l hl hi, zero_mul]
  · rw [hY l j hj (not_le.mp hl), mul_zero]

/-- The condition `Thr t` passes to a right inverse. -/
theorem Thr.of_mul_eq_one {t : ℕ} {Y Z : Matrix (Fin n) (Fin n) F} (hY : Thr t Y)
    (hZ : Y * Z = 1) : Thr t Z := by
  let _ : Invertible Y := invertibleOfRightInverse Y Z hZ
  have hb : Y.BlockTriangular (fun i : Fin n => if t < (i : ℕ) then (1 : ℕ) else 0) := by
    intro i j hij
    by_cases hi : t < (i : ℕ)
    · by_cases hj : t < (j : ℕ)
      · simp only [hi, hj, ite_true, lt_self_iff_false] at hij
      · exact hY i j (not_lt.mp hj) hi
    · simp only [hi, ite_false, Nat.not_lt_zero] at hij
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [Matrix.inv_eq_right_inv hZ] at hinv
  intro i j hj hi
  apply hinv
  show (if t < (j : ℕ) then (1 : ℕ) else 0) < (if t < (i : ℕ) then (1 : ℕ) else 0)
  rw [ite_eq_right (not_lt.mpr hj), ite_eq_left hi]
  exact Nat.zero_lt_one

/-- Triangularity outside the middle block of indices `[a, n - 1 - a]`. -/
def IsTri (a : ℕ) (Y : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ t : ℕ, (t < a ∨ n - 1 - a ≤ t) → Thr t Y

/-- The middle indices `a ≤ i ≤ n - 1 - a`. -/
def middle (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => a ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 1 - a

theorem mem_middle {a : ℕ} {i : Fin n} :
    i ∈ middle n a ↔ a ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 1 - a := by
  simp [middle]

theorem rev_mem_middle {a : ℕ} (i : Fin n) :
    Fin.revPerm i ∈ middle n a ↔ i ∈ middle n a := by
  rw [mem_middle, mem_middle, Fin.revPerm_apply, Fin.val_rev]
  have := i.isLt
  omega

theorem OffDiagonalOn.thr {a t : ℕ} {k : Matrix (Fin n) (Fin n) F}
    (hk : OffDiagonalOn (middle n a) k) (ht : t < a ∨ n - 1 - a ≤ t) : Thr t k := by
  intro i j hj hi
  apply hk (fun h => by subst h; omega)
  rcases ht with ht | ht
  · right
    rw [mem_middle]
    omega
  · left
    rw [mem_middle]
    omega

/-- **One step of the reduction.** If `Y` is a similitude, triangular outside the middle
block `[a, n - 1 - a]` with `a < n - 1 - a`, an integral isometry supported on the middle
block makes it triangular outside `[a + 1, n - 2 - a]`. -/
theorem exists_step (hc : ∀ x, c (c x) = x) (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1) {a : ℕ}
    (ha : 2 * a + 2 ≤ n) {Y : Matrix (Fin n) (Fin n) F} {μ : F} (hμ : μ ≠ 0)
    (hY : Y * adjoint Fin.revPerm c Y = μ • 1) (hT : IsTri a Y) :
    ∃ k, IntegralIsometry v Fin.revPerm c k ∧ IsTri (a + 1) (Y * k) := by
  classical
  set r : Equiv.Perm (Fin n) := Fin.revPerm with hrdef
  have hr : ∀ i, r (r i) = i := fun i => by simp [r]
  have hrv : ∀ i : Fin n, ((r i : Fin n) : ℕ) = n - 1 - (i : ℕ) := fun i => by
    simp only [r, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hfixed : ∀ i j : Fin n, r i = i → r j = j → i = j := by
    intro i j hi hj
    have h1 := congrArg Fin.val hi
    have h2 := congrArg Fin.val hj
    rw [hrv] at h1 h2
    exact Fin.ext (by omega)
  have hcinj : ∀ x, c x = 0 → x = 0 := fun x h => by rw [← hc x, h, map_zero]
  set s := middle n a with hsdef
  have hs : ∀ i, r i ∈ s ↔ i ∈ s := rev_mem_middle
  let ia : Fin n := ⟨a, by omega⟩
  have hria : ((r ia : Fin n) : ℕ) = n - 1 - a := hrv ia
  have hia_s : ia ∈ s := mem_middle.mpr ⟨le_rfl, by show a ≤ n - 1 - a; omega⟩
  have hria_ne : r ia ≠ ia := fun h => by
    have := congrArg Fin.val h
    rw [hria] at this
    change n - 1 - a = a at this
    omega
  have hYadj : ∀ i j, ∑ l, Y i l * c (Y (r j) (r l)) = if i = j then μ else 0 := by
    intro i j
    have h := congrFun (congrFun hY i) j
    simp only [Matrix.mul_apply, adjoint_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h
  have hThr : ∀ t, t < a → Thr t Y := fun t ht => hT t (Or.inl ht)
  -- the vector `u = μ Y⁻¹ e_a`, read off from the row `rev a` of `Y`
  let u : Fin n → F := fun l => c (Y (r ia) (r l))
  have hu_out : ∀ l : Fin n, n - 1 - a < (l : ℕ) → u l = 0 := by
    intro l hl
    have hl' := l.isLt
    have h : Y (r ia) (r l) = 0 :=
      hThr ((r l : Fin n) : ℕ) (by rw [hrv]; omega) (r ia) (r l) le_rfl
        (by rw [hrv, hria]; omega)
    simp only [u, h, map_zero]
  let w₀ : Fin n → F := fun l => if a ≤ (l : ℕ) then u l else 0
  have hw₀s : ∀ l, l ∉ s → w₀ l = 0 := by
    intro l hl
    rw [mem_middle] at hl
    by_cases h : a ≤ (l : ℕ)
    · simp only [w₀, h, ite_true]
      exact hu_out l (by omega)
    · simp only [w₀, h, ite_false]
  have hYw₀ : ∀ i : Fin n, a ≤ (i : ℕ) → ∑ l, Y i l * w₀ l = if i = ia then μ else 0 := by
    intro i hi
    rw [← hYadj i ia]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : a ≤ (l : ℕ)
    · simp only [w₀, hl, ite_true, u]
    · have h0 : Y i l = 0 := hThr l (by omega) i l le_rfl (by omega)
      simp only [h0, zero_mul]
  have hiso₀ : pairing r c w₀ w₀ = 0 := by
    have hu : pairing r c u u = 0 := by
      have h := hYadj (r ia) ia
      rw [ite_eq_right hria_ne] at h
      refine Eq.trans ?_ h
      unfold pairing
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [u, hc, hr]
    unfold pairing at hu ⊢
    refine Eq.trans ?_ hu
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk' := k.isLt
    by_cases hk : a ≤ (k : ℕ)
    · by_cases hrk : a ≤ ((r k : Fin n) : ℕ)
      · simp only [w₀, hk, hrk, ite_true]
      · have h0 : u k = 0 := hu_out k (by rw [hrv] at hrk; omega)
        simp only [w₀, hk, hrk, ite_true, ite_false, map_zero, h0, mul_zero]
    · have h0 : u (r k) = 0 := hu_out (r k) (by rw [hrv]; omega)
      simp only [w₀, hk, ite_false, mul_zero, h0, map_zero, zero_mul]
  have hne : ∃ l, w₀ l ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hYw₀ ia le_rfl
    rw [ite_eq_left rfl] at h'
    simp only [h, mul_zero, Finset.sum_const_zero] at h'
    exact hμ h'.symm
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨f₀, -, hf₀⟩ := Finset.exists_max_image Finset.univ (fun i => v (w₀ i))
    ⟨ia, Finset.mem_univ _⟩
  have hγ : 0 < v (w₀ f₀) :=
    lt_of_lt_of_le (v.pos_iff.mpr hl₀) (hf₀ l₀ (Finset.mem_univ _))
  obtain ⟨f, hfr, hfmax⟩ : ∃ f, r f ≠ f ∧ ∀ i, v (w₀ i) ≤ v (w₀ f) := by
    by_contra h
    push Not at h
    have hsmall : ∀ i, r i ≠ i → v (w₀ i) < v (w₀ f₀) := by
      intro i hi
      obtain ⟨j, hj⟩ := h i hi
      exact lt_of_lt_of_le hj (hf₀ j (Finset.mem_univ _))
    exact lt_irrefl _ (isotropic_lt hr hc hv hfixed hiso₀ hγ hsmall f₀)
  have hwf : w₀ f ≠ 0 := v.pos_iff.mp (lt_of_lt_of_le hγ (hfmax f₀))
  have hfs : f ∈ s := by
    by_contra h
    exact hwf (hw₀s f h)
  -- normalize the vector at the paired pivot `f`
  let w : Fin n → F := fun i => (w₀ f)⁻¹ * w₀ i
  have hw_f : w f = 1 := inv_mul_cancel₀ hwf
  have hw_le : ∀ i, v (w i) ≤ 1 := by
    intro i
    calc v (w i) = (v (w₀ f))⁻¹ * v (w₀ i) := by simp only [w, map_mul, map_inv₀]
      _ ≤ (v (w₀ f))⁻¹ * v (w₀ f) := mul_le_mul_right (hfmax i) _
      _ = 1 := inv_mul_cancel₀ (v.ne_zero_iff.mpr hwf)
  have hw_out : ∀ i, i ∉ s → w i = 0 := fun i hi => by simp only [w, hw₀s i hi, mul_zero]
  have hw_iso : pairing r c w w = 0 := by
    have h : pairing r c w w = c ((w₀ f)⁻¹) * (w₀ f)⁻¹ * pairing r c w₀ w₀ := by
      unfold pairing
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [w, map_mul]
      ring
    rw [h, hiso₀, mul_zero]
  obtain ⟨U, hU, hUs, hUf, -⟩ :=
    exists_isometry_col hr hc hv hs hfs hfr w hw_f hw_le hw_out hw_iso
  obtain ⟨e, hea, her, hes⟩ := exists_paired_perm hr hs hia_s hfs hria_ne hfr
  obtain ⟨hP, hPs⟩ := perm_isometry (v := v) (c := c) e her hes
  have hkcol : ∀ i, (U * (e⁻¹).permMatrix F) i ia = w i := by
    intro i
    simp only [Matrix.mul_apply, permMatrix_inv_apply]
    rw [Finset.sum_eq_single (e ia)]
    · simp [hea, hUf]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hkiso := IntegralIsometry.mul hU hP
  have hks := hUs.mul hPs
  set k := U * (e⁻¹).permMatrix F with hk
  refine ⟨k, hkiso, ?_⟩
  set Z := Y * k with hZ
  have hZsim : Z * adjoint r c Z = μ • 1 := by
    rw [hZ, adjoint_mul, mul_assoc, ← mul_assoc k, hkiso.2, one_mul, hY]
  have hZold : ∀ t, (t < a ∨ n - 1 - a ≤ t) → Thr t Z :=
    fun t ht => (hT t ht).mul (OffDiagonalOn.thr hks ht)
  have hZa : Thr a Z := by
    intro i j hj hi
    rcases Nat.lt_or_ge (j : ℕ) a with hja | hja
    · exact hZold (j : ℕ) (Or.inl hja) i j le_rfl (by omega)
    · have hjia : j = ia := Fin.ext (show (j : ℕ) = a by omega)
      subst hjia
      have h1 : Z i ia = (w₀ f)⁻¹ * ∑ l, Y i l * w₀ l := by
        simp only [Z, Matrix.mul_apply, hkcol, w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hYw₀ i hi.le, ite_eq_right (fun h => by rw [h] at hi; exact lt_irrefl _ hi), mul_zero]
  have hZrow : ∀ j : Fin n, (j : ℕ) < n - 1 - a → Z (r ia) j = 0 := by
    have hinv : Z * (μ⁻¹ • adjoint r c Z) = 1 := by
      rw [Matrix.mul_smul, hZsim, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hT' := hZa.of_mul_eq_one hinv
    intro j hj
    have h := hT' (r j) ia le_rfl (by rw [hrv]; omega)
    rw [Matrix.smul_apply, adjoint_apply, hr, smul_eq_mul] at h
    exact hcinj _ ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hμ))
  intro t ht
  rcases Nat.lt_or_ge t a with h | h
  · exact hZold t (Or.inl h)
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    exact hZa
  rcases Nat.lt_or_ge t (n - 1 - a) with h' | h'
  · intro i j hj hi
    have hi' := i.isLt
    rcases Nat.lt_or_ge (n - 1 - a) (i : ℕ) with hi'' | hi''
    · exact hZold (n - 1 - a) (Or.inr le_rfl) i j (by omega) hi''
    · have hii : i = r ia := Fin.ext (by rw [hria]; omega)
      rw [hii]
      exact hZrow j (by omega)
  · exact hZold t (Or.inr h')

/-- **Iwasawa decomposition for the antidiagonal form.** Every similitude for the standard
antidiagonal form becomes upper triangular after right multiplication by an integral
isometry. -/
theorem antidiagonalIwasawa (hc : ∀ x, c (c x) = x) (hv : ∀ x, v x ≤ 1 → v (c x) ≤ 1)
    (X : Matrix (Fin n) (Fin n) F) {μ : F} (hμ : μ ≠ 0)
    (hX : X * adjoint Fin.revPerm c X = μ • 1) :
    ∃ B, IntegralIsometry v Fin.revPerm c B ∧ (X * B).IsUpperTriangular := by
  have key : ∀ a, 2 * a ≤ n →
      ∃ B, IntegralIsometry v Fin.revPerm c B ∧ IsTri a (X * B) := by
    intro a
    induction a with
    | zero =>
      intro _
      refine ⟨1, isometry_one, fun t ht i j _ hi => ?_⟩
      have := i.isLt
      omega
    | succ a ih =>
      intro ha
      obtain ⟨B, hB, hT⟩ := ih (by omega)
      have hsim : (X * B) * adjoint Fin.revPerm c (X * B) = μ • 1 := by
        rw [adjoint_mul, mul_assoc, ← mul_assoc B, hB.2, one_mul, hX]
      obtain ⟨k, hk, hT'⟩ := exists_step hc hv (by omega) hμ hsim hT
      exact ⟨B * k, IntegralIsometry.mul hB hk, by rwa [← mul_assoc]⟩
  obtain ⟨B, hB, hT⟩ := key (n / 2) (by omega)
  refine ⟨B, hB, fun i j hij => ?_⟩
  have hij' : (j : ℕ) < (i : ℕ) := hij
  exact hT (j : ℕ) (by omega) i j le_rfl hij'

end Iwasawa

end Langlands.Shimura.AntidiagonalIwasawa
