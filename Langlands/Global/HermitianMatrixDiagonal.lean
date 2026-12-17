import Langlands.Global.SimilitudeMatrixAdjoint

/-! # Diagonalizing a hermitian matrix over a rational division algebra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.AlgebraInvolution
open Matrix
variable {D ι : Type} [DivisionRing D] [Algebra ℚ D] [Fintype ι] [DecidableEq ι]
  (θ : AlgebraInvolution ℚ D)
local notation "M" => Matrix ι ι D
local notation "S" => θ.matrixStar ι

/-- A change of basis acts on the Gram matrix by hermitian congruence. -/
def gramCongruence (P : Mˣ) (G : M) : M := (S) P * G * P

theorem gramCongruence_one (G : M) : θ.gramCongruence 1 G = G := by
  simp [gramCongruence]

theorem gramCongruence_mul (P Q : Mˣ) (G : M) :
    θ.gramCongruence (P*Q) G = θ.gramCongruence Q (θ.gramCongruence P G) := by
  simp only [gramCongruence, Units.val_mul, apply_mul, mul_assoc]

theorem gramCongruence_isUnit (P : Mˣ) {G : M} (h : IsUnit G) :
    IsUnit (θ.gramCongruence P G) :=
  (((S).units P).isUnit.mul h).mul P.isUnit

theorem gramCongruence_hermitian (P : Mˣ) {G : M} (h : (S) G = G) :
    (S) (θ.gramCongruence P G) = θ.gramCongruence P G := by
  simp only [gramCongruence, apply_mul, apply_apply, h, mul_assoc]

private def gramRow (i : ι) (r : ι → D) : M := fun j k => if j = i then r k else 0

omit [Algebra ℚ D] in
private theorem mul_gramRow (G : M) (i : ι) (r : ι → D) (j k : ι) :
    (G * gramRow i r) j k = G j i * r k := by
  simp [Matrix.mul_apply, gramRow]

private theorem starGramRow_mul (G : M) (i : ι) (r : ι → D) (j k : ι) :
    ((S) (gramRow i r) * G) j k = θ (r j) * G i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [gramRow]
  · intro l _ hl
    simp [gramRow, hl]
  · simp

private def gramShear (i : ι) (r : ι → D) (h : r i = 0) : Mˣ :=
  have hz : gramRow i r * gramRow i r = 0 := by
    ext j k
    rw [mul_gramRow]
    simp [gramRow,h]
  ⟨1 + gramRow i r, 1 - gramRow i r,
    by rw [add_mul, one_mul, mul_sub, mul_one, hz, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hz, add_zero, add_sub_cancel_right]⟩

private theorem gramCongruence_shear (i : ι) (r : ι → D) (h : r i = 0) (G : M) (j k : ι) :
    θ.gramCongruence (gramShear i r h) G j k =
      G j k + θ (r j) * G i k + (G j i + θ (r j) * G i i) * r k := by
  change (((S) (1 + gramRow i r) * G) * (1 + gramRow i r)) j k = _
  rw [apply_add, apply_one, add_mul, one_mul, mul_add, mul_one, Matrix.add_apply,
      mul_gramRow, Matrix.add_apply, Matrix.add_apply, starGramRow_mul, starGramRow_mul]

private def offBlock (s : Finset ι) (G : M) : Prop :=
  ∀ i ∉ s, ∀ j, j ≠ i → G i j = 0

private theorem offBlock_shear {s : Finset ι} {G : M} (hG : offBlock s G)
    {i : ι} (hi : i ∈ s) {r : ι → D} (h : r i = 0) (hr : ∀ j ∉ s, r j = 0) :
    offBlock s (θ.gramCongruence (gramShear i r h) G) := by
  intro j hj k hk
  rw [gramCongruence_shear, hr j hj, hG j hj k hk, hG j hj i (by rintro rfl; contradiction)]
  simp

omit [Algebra ℚ D] in
private theorem row_nonzero {G : M} (hu : IsUnit G) (i : ι) : ∃ j, G i j ≠ 0 := by
  by_contra! h
  have hx := congrArg (fun X : M => X i i) hu.unit.val_inv
  change (G * (↑hu.unit⁻¹ : M)) i i = (1 : M) i i at hx
  simp [Matrix.mul_apply,h] at hx

private theorem exists_gramPivot {s : Finset ι} (hs : s.Nonempty) {G : M}
    (hu : IsUnit G) (hh : (S) G = G) (hb : offBlock s G) :
    ∃ (P : Mˣ) (i : ι), i ∈ s ∧ offBlock s (θ.gramCongruence P G) ∧
      θ.gramCongruence P G i i ≠ 0 := by
  by_cases hd : ∃ i ∈ s, G i i ≠ 0
  · obtain ⟨i,hi,hi'⟩ := hd
    exact ⟨1,i,hi,by rw [gramCongruence_one]; exact hb,by rwa [gramCongruence_one]⟩
  push Not at hd
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hij⟩ := row_nonzero hu i
  have hji : j ≠ i := by rintro rfl; exact hij (hd _ hi)
  have hstar : θ (G i j) = G j i := congrArg (fun X : M => X j i) hh
  have hj : j ∈ s := by
    by_contra hj
    apply hij
    rw [← θ.apply_apply (G i j), hstar, hb j hj i hji.symm, apply_zero]
  let r : ι → D := fun k => if k = i then (G i j)⁻¹ else 0
  have hr : r j = 0 := by simp [r, hji]
  have hri : r i = (G i j)⁻¹ := by simp [r]
  have hs' (k) (hk : k ∉ s) : r k = 0 := by
    have hki : k ≠ i := by rintro rfl; contradiction
    simp [r, hki]
  refine ⟨gramShear j r hr,i,hi,offBlock_shear θ hb hj hr hs',?_⟩
  have ht : θ (r i) * G j i = 1 := by
    rw [← hstar, ← apply_mul, hri, mul_inv_cancel₀ hij, apply_one]
  rw [gramCongruence_shear, hd i hi, hd j hj, ht, mul_zero, add_zero, zero_add,
    hri, mul_inv_cancel₀ hij, one_add_one_eq_two]
  simpa using (algebraMap ℚ D).injective.ne (two_ne_zero (α := ℚ))

private theorem exists_gramReduction {s : Finset ι} (hs : s.Nonempty) {G : M}
    (hu : IsUnit G) (hh : (S) G = G) (hb : offBlock s G) :
    ∃ (P : Mˣ) (i : ι), i ∈ s ∧ offBlock (s.erase i) (θ.gramCongruence P G) := by
  obtain ⟨P,i,hi,hb',hp⟩ := θ.exists_gramPivot hs hu hh hb
  let H := θ.gramCongruence P G
  let r : ι → D := fun k => if k = i then 0 else -((H i i)⁻¹ * H i k)
  have hr : r i = 0 := by simp [r]
  have hs' (k) (hk : k ∉ s) : r k = 0 := by
    have hki : i ≠ k := by rintro rfl; contradiction
    have he : θ (H k i) = H i k := congrArg (fun X : M => X i k) (θ.gramCongruence_hermitian P hh)
    have hz : H k i = 0 := hb' k hk i hki
    rw [hz, apply_zero] at he
    simp [r, ← he]
  refine ⟨P * gramShear i r hr,i,hi,?_⟩
  rw [gramCongruence_mul]
  intro j hj k hk
  by_cases hji : j = i
  · subst j
    change θ.gramCongruence (gramShear i r hr) H i k = 0
    change H i i ≠ 0 at hp
    rw [gramCongruence_shear, hr, apply_zero, zero_mul, zero_mul, add_zero, add_zero,
      show r k = -((H i i)⁻¹ * H i k) by simp [r,hk], mul_neg, ← mul_assoc,
      mul_inv_cancel₀ hp, one_mul, add_neg_cancel]
  · exact θ.offBlock_shear hb' hi hr hs' j (fun hj' => hj (Finset.mem_erase.mpr ⟨hji,hj'⟩)) k hk

private theorem exists_gramDiagonal (s : Finset ι) {G : M}
    (hu : IsUnit G) (hh : (S) G = G) (hb : offBlock s G) :
    ∃ P : Mˣ, offBlock ∅ (θ.gramCongruence P G) := by
  induction s using Finset.strongInductionOn generalizing G with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1, by rwa [gramCongruence_one]⟩
    obtain ⟨P,i,hi,hb'⟩ := θ.exists_gramReduction hs hu hh hb
    obtain ⟨Q,hQ⟩ := ih _ (Finset.erase_ssubset hi) (θ.gramCongruence_isUnit P hu)
      (θ.gramCongruence_hermitian P hh) hb'
    exact ⟨P*Q, by rwa [gramCongruence_mul]⟩

/-- An invertible hermitian Gram matrix is congruent to a diagonal matrix of
nonzero symmetric entries, also when the division algebra is noncommutative. -/
theorem exists_gramCongruence_diagonal {G : M} (hu : IsUnit G) (hh : (S) G = G) :
    ∃ (P : Mˣ) (d : ι → Dˣ), (∀ i, θ (d i : D) = d i) ∧
      θ.gramCongruence P G = Matrix.diagonal fun i => (d i : D) := by
  obtain ⟨P,hP⟩ := θ.exists_gramDiagonal Finset.univ hu hh (by intro i hi; simp at hi)
  let H := θ.gramCongruence P G
  have hn (i : ι) : H i i ≠ 0 := by
    obtain ⟨j,hj⟩ := row_nonzero (θ.gramCongruence_isUnit P hu) i
    by_cases h : j = i
    · subst j; exact hj
    · exact (hj (hP i (by simp) j h)).elim
  refine ⟨P,fun i => Units.mk0 _ (hn i),?_,?_⟩
  · intro i
    exact congrArg (fun X : M => X i i) (θ.gramCongruence_hermitian P hh)
  · ext i j
    by_cases h : j = i
    · subst j; rw [diagonal_apply_eq]; rfl
    · rw [diagonal_apply_ne _ (Ne.symm h), hP i (by simp) j h]

end Langlands.Shimura.AlgebraInvolution
