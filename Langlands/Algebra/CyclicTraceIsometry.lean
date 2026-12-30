import Langlands.Algebra.CyclicTraceCoordinates

/-! # Comparing cyclic trace forms by scaling and exchange of coordinates -/

noncomputable section
universe u
namespace Langlands.CentralDivision.CyclicTrace

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {d : ℕ}
  (σ : L ≃ₐ[K] L) (c : Kˣ)

/-- Scale the smaller positive exponent in each pair of complementary exponents. -/
def scale : (Fin d → L) ≃ₗ[K] (Fin d → L) where
  toFun X i := if 0 < i.val ∧ 2 * i.val < d then (c : K) • X i else X i
  invFun X i := if 0 < i.val ∧ 2 * i.val < d then (c : K)⁻¹ • X i else X i
  left_inv X := by
    funext i
    dsimp only
    split <;> simp_all [inv_smul_smul₀ c.ne_zero]
  right_inv X := by
    funext i
    dsimp only
    split <;> simp_all [smul_inv_smul₀ c.ne_zero]
  map_add' X Y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp [smul_add]
  map_smul' a X := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · exact smul_comm _ _ _
    · rfl

theorem scale_apply (X : Fin d → L) (i : Fin d) :
    scale c X i = if 0 < i.val ∧ 2 * i.val < d then (c : K) • X i else X i := rfl

/-- Exchange the coordinate at `m` with a supplementary copy of the field. -/
def exchange (K L : Type u) [Field K] [Field L] [Algebra K L] (m : Fin d) :
    ((Fin d → L) × L) ≃ₗ[K] ((Fin d → L) × L) where
  toFun p := (fun i => if i = m then p.2 else p.1 i, p.1 m)
  invFun p := (fun i => if i = m then p.2 else p.1 i, p.1 m)
  left_inv p := by
    apply Prod.ext
    · funext i
      by_cases h : i = m <;> simp [h]
    · simp
  right_inv p := by
    apply Prod.ext
    · funext i
      by_cases h : i = m <;> simp [h]
    · simp
  map_add' p q := by
    apply Prod.ext
    · funext i
      by_cases h : i = m <;> simp [h]
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · funext i
      by_cases h : i = m <;> simp [h]
    · rfl

theorem term_match (X Y : Fin d → L)
    (hY : ∀ i : Fin d, 2 * i.val ≠ d → Y i = scale c X i) (i k : Fin d)
    (h : i.val + k.val = d → i ≠ k) : term σ c X i k = term σ 1 Y i k := by
  unfold term
  split_ifs with hz hd
  · rw [hY i (by omega), hY k (by omega), scale_apply, scale_apply,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · specialize h hd
    rw [hY i (by omega), hY k (by omega), scale_apply, scale_apply, Units.val_one, one_mul]
    by_cases hi : i.val < k.val
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), smul_mul_assoc, map_smul, smul_eq_mul]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), map_smul, mul_smul_comm, map_smul, smul_eq_mul]
  · rfl

theorem even_sum (X Y : Fin d → L) (m : Fin d) (hm : 2 * m.val = d)
    (hY : ∀ i, i ≠ m → Y i = scale c X i) :
    (∑ i, ∑ k, term σ c X i k) + Algebra.trace K L (Y m * (σ ^ m.val) (Y m)) =
      (∑ i, ∑ k, term σ 1 Y i k) + (c : K) * Algebra.trace K L (X m * (σ ^ m.val) (X m)) := by
  have hterm (i k : Fin d) (h : i ≠ m ∨ k ≠ m) :
      term σ c X i k = term σ 1 Y i k :=
    term_match σ c X Y (fun j hj => hY j (by omega)) i k (by omega)
  rw [add_comm (∑ i, ∑ k, term σ 1 Y i k),
    ← sub_eq_sub_iff_add_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · unfold term
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Units.val_one, one_mul]
    · intro k _ hk
      rw [hterm m k (.inr hk), sub_self]
    · simp
  · intro i _ hi
    exact sub_eq_zero.mpr (Finset.sum_congr rfl (fun k _ => hterm i k (.inl hi)))
  · simp

variable {σ c} {B C : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B]
  [Ring C] [Algebra K C] [FiniteDimensional K C] [FiniteDimensional K L] [IsGalois K L]
  [CharZero K] (A : Model B σ d c) (S : Model C σ d 1)

/-- In odd degree there are no nonzero self-complementary powers. -/
theorem odd_isometry (h : ¬ Even d) :
    ∃ e : B ≃ₗ[K] C, ∀ x : B, A.T x = S.T (e x) ∧ A.T (x ^ 2) = S.T (e x ^ 2) := by
  refine ⟨(A.equiv.symm.trans (scale c)).trans S.equiv, fun x => ?_⟩
  obtain ⟨X, rfl⟩ := A.equiv.surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  constructor
  · rw [A.trace_equiv, S.trace_equiv, scale_apply, ite_eq_right (by simp)]
  · rw [A.trace_square, S.trace_square]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      term_match σ c X _ (fun _ _ => rfl) i k ?_
    rintro hik rfl
    exact h ⟨i.val, hik.symm⟩

/-- In degree twice `m`, exchange the middle power with the extra coordinate. -/
theorem even_isometry (m : Fin d) (hm : 2 * m.val = d) :
    ∃ e : (B × L) ≃ₗ[K] (C × L), ∀ p : B × L,
      A.T p.1 = S.T (e p).1 ∧
      A.T (p.1 ^ 2) + Algebra.trace K L (p.2 * (σ ^ m.val) p.2) =
        S.T ((e p).1 ^ 2) + (c : K) * Algebra.trace K L ((e p).2 * (σ ^ m.val) (e p).2) := by
  let idL := LinearEquiv.refl K L
  refine ⟨(((A.equiv.symm.trans (scale c)).prodCongr idL).trans
    (exchange K L m)).trans (S.equiv.prodCongr idL), ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨X, rfl⟩ := A.equiv.surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply, idL, LinearEquiv.refl_apply]
  let Y : Fin d → L := fun i => if i = m then y else scale c X i
  have hY (i : Fin d) (hi : i ≠ m) : Y i = scale c X i := ite_eq_right hi
  have hYm : Y m = y := ite_eq_left rfl
  have hm' : scale c X m = X m := by rw [scale_apply, ite_eq_right (by omega)]
  constructor
  · change A.T (A.equiv X) = S.T (S.equiv Y)
    have h0 : (⟨0, S.pos⟩ : Fin d) ≠ m := by
      intro he
      have hv : 0 = m.val := congrArg Fin.val he
      omega
    rw [A.trace_equiv, S.trace_equiv, hY _ h0, scale_apply, ite_eq_right (by simp)]
  · change A.T (A.equiv X ^ 2) + Algebra.trace K L (y * (σ ^ m.val) y) =
      S.T (S.equiv Y ^ 2) + (c : K) * Algebra.trace K L (scale c X m * (σ ^ m.val) (scale c X m))
    rw [A.trace_square, S.trace_square, hm', ← hYm]
    exact even_sum σ c X Y m hm hY

end Langlands.CentralDivision.CyclicTrace
