import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.Tactic.FinCases

/-! # Discriminant and Witt index in rational even orthogonal coordinates -/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

open EpsilonHermitianForm

variable {m : ℕ} {F : Type*} [Field F] (d : Fˣ)

private lemma colLeft (v : Space m F) (i : Fin m) :
    form m d v (Pi.single (.inl (some i)) 1) = v (.inr (some i)) := by
  change pairing m d v _ = _
  simp [pairing, Pi.single_apply]

private lemma colRight (v : Space m F) (i : Fin m) :
    form m d v (Pi.single (.inr (some i)) 1) = v (.inl (some i)) := by
  change pairing m d v _ = _
  simp [pairing, Pi.single_apply]

private lemma colX (v : Space m F) :
    form m d v (Pi.single (.inl none) 1) = 2 * v (.inl none) := by
  change pairing m d v _ = _
  simp [pairing]

private lemma colY (v : Space m F) :
    form m d v (Pi.single (.inr none) 1) = -(2 * (d.val * v (.inr none))) := by
  change pairing m d v _ = _
  simp [pairing]

variable (m)

theorem form_nondegenerate [CharZero F] : (form m d).Nondegenerate := by
  intro v hv
  funext i
  rcases i with (_ | i) | (_ | i)
  · simpa [colX] using hv (Pi.single (.inl none) 1)
  · simpa [colRight] using hv (Pi.single (.inr (some i)) 1)
  · simpa [colY, d.ne_zero] using hv (Pi.single (.inr none) 1)
  · simpa [colLeft] using hv (Pi.single (.inl (some i)) 1)

private def planeIndex : Fin 2 × Half m ≃ Index m where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
  left_inv := by rintro ⟨i, k⟩; fin_cases i <;> rfl
  right_inv := by rintro (k | k) <;> rfl

private def planeGram : Half m → Matrix (Fin 2) (Fin 2) F
  | none => !![2, 0; 0, -(2 * d.val)]
  | some _ => !![0, 1; 1, 0]

private lemma gram_blocks :
    (gram m d).submatrix (planeIndex m) (planeIndex m) =
      Matrix.blockDiagonal (planeGram m d) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [Matrix.blockDiagonal_apply', planeIndex, planeGram, gram, colLeft, colRight,
      colX, colY, Pi.single_apply, eq_comm]

theorem signed_det_gram : (-1 : F) ^ (m + 1) * (gram m d).det = 4 * d.val := by
  rw [← Matrix.det_submatrix_equiv_self (planeIndex m), gram_blocks,
    Matrix.det_blockDiagonal, Fintype.prod_option]
  simp [planeGram, Matrix.det_fin_two, pow_succ]
  ring_nf
  rw [Nat.mul_comm m 2, pow_mul]
  simp

/-- Left hyperbolic coordinates with zero binary part. -/
private def leftMap (F : Type*) [Field F] : (Fin m → F) →ₗ[F] Space m F where
  toFun a := Sum.elim (Option.elim · 0 a) (fun _ => 0)
  map_add' := by
    intro a b
    funext i
    rcases i with (_ | i) | i <;> simp
  map_smul' := by
    intro c a
    funext i
    rcases i with (_ | i) | i <;> simp

private lemma binary_zero [CharZero F] (hd : ¬ IsSquare d.val) (v : Space m F)
    (hv : form m d v v = 0) (hr : ∀ i, v (.inr (some i)) = 0) :
    v (.inl none) = 0 ∧ v (.inr none) = 0 := by
  change pairing m d v v = 0 at hv
  simp [pairing, hr, sub_eq_zero] at hv
  by_cases hy : v (.inr none) = 0
  · simp [hy] at hv
    exact ⟨hv, hy⟩
  · apply (hd _).elim
    refine ⟨v (.inl none) / v (.inr none), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy), ← mul_assoc, hv]

private lemma witt_nonsquare [CharZero F] (hd : ¬ IsSquare d.val) :
    (form m d).wittIndex = m := by
  have hinj : Function.Injective (leftMap m F) := by
    intro a b h
    funext i
    exact congrFun h (.inl (some i))
  have hiso : (form m d).IsTotallyIsotropic (LinearMap.range (leftMap m F)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change pairing m d _ _ = 0
    simp [pairing, leftMap]
  have hmax : ∀ W, (form m d).IsTotallyIsotropic W →
      LinearMap.range (leftMap m F) ≤ W → W = LinearMap.range (leftMap m F) := by
    intro W hW hle
    apply le_antisymm _ hle
    intro v hv
    have hr (i : Fin m) : v (.inr (some i)) = 0 := by
      rw [← colLeft d v i]
      apply hW _ hv _ (hle _)
      refine ⟨Pi.single i 1, ?_⟩
      funext j
      rcases j with (_ | j) | j <;> simp [leftMap, Pi.single_apply]
    obtain ⟨hx, hy⟩ := binary_zero m d hd v (hW _ hv _ hv) hr
    refine ⟨fun i => v (.inl (some i)), ?_⟩
    funext j
    rcases j with (_ | j) | (_ | j) <;> simp [leftMap, hx, hy, hr]
  rw [← finrank_eq_wittIndex_of_maximal (form_nondegenerate m d) hiso hmax,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Add the binary line `(r,1)` to the left hyperbolic coordinates. -/
private def splitMap (r : F) : (Half m → F) →ₗ[F] Space m F where
  toFun a := Sum.elim (Option.elim · (r * a none) (fun i => a (some i)))
    (Option.elim · (a none) (fun _ => 0))
  map_add' := by
    intro a b
    funext i
    rcases i with (_ | i) | (_ | i) <;> simp [mul_add]
  map_smul' := by
    intro c a
    funext i
    rcases i with (_ | i) | (_ | i) <;> simp [mul_left_comm]

private lemma witt_square [CharZero F] (hd : IsSquare d.val) :
    (form m d).wittIndex = m + 1 := by
  obtain ⟨r, hr⟩ := hd
  have hinj : Function.Injective (splitMap m r) := by
    intro a b h
    funext i
    cases i with
    | none => exact congrFun h (.inr none)
    | some i => exact congrFun h (.inl (some i))
  have hiso : (form m d).IsTotallyIsotropic (LinearMap.range (splitMap m r)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change pairing m d _ _ = 0
    simp [pairing, splitMap, hr]
    ring
  apply le_antisymm
  · obtain ⟨W, hW, hdim⟩ := exists_isTotallyIsotropic_finrank_eq_wittIndex (h := form m d)
    have hle := Submodule.finrank_mono (isTotallyIsotropic_iff_le_orthogonal.mp hW)
    have hsum := finrank_add_finrank_orthogonal (form_nondegenerate m d) W
    have hspace : Module.finrank F (Space m F) = m + 1 + (m + 1) := by
      simp [Space, Index, Half]
    rw [hspace] at hsum
    omega
  · simpa [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Half] using
      finrank_le_wittIndex hiso

/-- The rational form has signed discriminant `4d` and Witt index determined by `d`. -/
theorem geometry : GeometryStatement := by
  intro F _ _ m d
  exact ⟨form_nondegenerate m d, signed_det_gram m d, witt_nonsquare m d, witt_square m d⟩

end Langlands.Endoscopy.EvenOrthogonal
