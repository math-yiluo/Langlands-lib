import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The common flag and the two split maximal isotropic extensions -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open EpsilonHermitianForm Module
open scoped _root_.Matrix

variable {m k : ℕ} {F : Type*} [Field F] {d : Fˣ}

private theorem flag_dim (F : Type*) [Field F] (hk : k ≤ m) :
    finrank F (flag m F k) = k := by
  let j : Fin k → Index m := fun i => .inl (some (i.castLE hk))
  have hj : Function.Injective j := by
    intro i i' h
    have he : i.castLE hk = i'.castLE hk := Option.some.inj (Sum.inl.inj h)
    exact Fin.ext (congrArg (@Fin.val m) he)
  have he : flag m F k = Submodule.span F (Set.range fun i => Pi.single (j i) 1) := by
    unfold flag
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castLE hk, i.isLt, rfl⟩
  rw [he]
  exact (finrank_span_eq_card ((Pi.linearIndependent_single_one (Index m) F).comp j hj)).trans (
    Fintype.card_fin k)

private theorem flag_zero {v : Space m F} (hv : v ∈ flag m F k) :
    (∀ i : Fin m, v (.inr (some i)) = 0) ∧ v (.inl none) = 0 ∧ v (.inr none) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x h => obtain ⟨i, _, rfl⟩ := h; simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | smul a x _ hx => simp [hx.1, hx.2.1, hx.2.2]

private theorem mem_last {v : Space m F} (hv : ∀ i : Fin m, v (.inr (some i)) = 0)
    (hx : v (.inl none) = 0) (hy : v (.inr none) = 0) : v ∈ flag m F m := by
  have he : v = ∑ i : Fin m, v (.inl (some i)) • Pi.single (.inl (some i)) (1 : F) := by
    funext j
    rcases j with (_ | i) | (_ | i) <;>
      simp [Finset.sum_apply, Pi.single_apply, hv, hx, hy]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, i.isLt, rfl⟩)

private def mid (m : ℕ) (r : F) : Space m F :=
  Pi.single (.inl none) r + Pi.single (.inr none) 1

private theorem mem_completion {r : F} {v : Space m F} : v ∈ completion m r ↔
    (∀ i : Fin m, v (.inr (some i)) = 0) ∧ v (.inl none) = r * v (.inr none) := by
  change v ∈ flag m F m ⊔ Submodule.span F {mid m r} ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨hv, h₁, h₂⟩ := flag_zero hx
    simp [mid, hv, h₁, h₂, mul_comm]
  · rintro ⟨hv, hx⟩
    refine ⟨v - v (.inr none) • mid m r, ?_, _,
      Submodule.mem_span_singleton.mpr ⟨v (.inr none), rfl⟩, sub_add_cancel _ _⟩
    apply mem_last <;> simp [mid, hv, hx, mul_comm]

private theorem eps_flag (k : ℕ) : epsilon m d ∈ (form m d).siegelParabolic (flag m F k) := by
  apply mem_siegelParabolic_of_le
  intro v hv
  have he : reflect m F v = v := by
    funext i
    by_cases hi : i = .inr none
    · simp [hi, reflect, (flag_zero hv).2.2]
    · simp [hi, reflect]
  exact he.symm ▸ hv

private theorem borel_iff (g : special m d) : g ∈ borel m d ↔
    ∀ k : Fin (m+1), g.val ∈ (form m d).siegelParabolic (flag m F k.val) :=
  Subgroup.mem_iInf

private theorem eps_borel (g : special m d) : action m d (-1) g ∈ borel m d ↔ g ∈ borel m d := by
  rw [borel_iff, borel_iff]
  have h : (action m d (-1) g).val = epsilon m d * g.val * (epsilon m d)⁻¹ := by
    change component m d (-1) * g.val * (component m d (-1))⁻¹ = _
    simp [component]
  rw [h]
  apply forall_congr'
  intro i
  have he := eps_flag (m := m) (d := d) i.val
  rw [mul_mem_cancel_right (inv_mem he), mul_mem_cancel_left he]

private theorem left_mem (i : Fin m) :
    Pi.single (.inl (some i)) (1 : F) ∈ flag m F m :=
  Submodule.subset_span ⟨i, i.isLt, rfl⟩

private theorem preserve_right_zero {g : full m d}
    (hg : g ∈ (form m d).siegelParabolic (flag m F m)) {v : Space m F}
    (hv : ∀ i : Fin m, v (.inr (some i)) = 0) (i : Fin m) : g.val v (.inr (some i)) = 0 := by
  let u : Space m F := Pi.single (.inl (some i)) 1
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ flag m F m, g.val w = u :=
    Submodule.mem_map.mp ((mem_siegelParabolic_iff.mp hg).symm ▸ left_mem i)
  have h : pairing m d (g.val w) (g.val v) = pairing m d w v := g.property w v
  obtain ⟨h₀, h₁, h₂⟩ := flag_zero hw
  rw [hw'] at h
  simpa [u, pairing, Pi.single_apply, hv, h₀, h₁, h₂] using h

private def orderEquiv (m : ℕ) : (Fin m ⊕ (Fin 2 ⊕ Fin m)) ≃ Index m where
  toFun
    | .inl i => .inl (some i)
    | .inr (.inl i) => if i = 0 then .inl none else .inr none
    | .inr (.inr i) => .inr (some i)
  invFun
    | .inl (some i) => .inl i
    | .inr (some i) => .inr (.inr i)
    | .inl none => .inr (.inl 0)
    | .inr none => .inr (.inl 1)
  left_inv := by
    rintro (i | (j | i))
    · rfl
    · fin_cases j <;> rfl
    · rfl
  right_inv := by rintro ((_ | i) | (_ | i)) <;> rfl

private theorem block_det {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix (I ⊕ J) (I ⊕ J) F) (h : M.toBlocks₂₁ = 0) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have he := Matrix.fromBlocks_toBlocks M
  rw [h] at he
  exact (congrArg Matrix.det he.symm).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

private theorem entry (g : full m d) (i j : Index m) :
    matrix g i j = g.val (Pi.single j 1) i := LinearMap.toMatrix'_apply _ _ _

private theorem outer_blocks {g : full m d}
    (hg : g ∈ (form m d).siegelParabolic (flag m F m)) :
    let M := (matrix g).submatrix (orderEquiv m) (orderEquiv m)
    M.toBlocks₁₁ᵀ * M.toBlocks₂₂.toBlocks₂₂ = 1 := by
  intro M
  ext i j
  have h : pairing m d (g.val (Pi.single (.inl (some i)) 1))
      (g.val (Pi.single (.inr (some j)) 1)) =
      pairing m d (Pi.single (.inl (some i)) 1) (Pi.single (.inr (some j)) 1) :=
    g.property _ _
  obtain ⟨h₀, h₁, h₂⟩ := flag_zero (apply_mem_of_mem_siegelParabolic hg (left_mem i))
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin m, matrix g (.inl (some k)) (.inl (some i)) *
    matrix g (.inr (some k)) (.inr (some j))) = _
  simp_rw [entry]
  simp only [pairing, h₀, h₁, h₂, zero_mul, mul_zero, add_zero, sub_zero] at h
  simpa [Pi.single_apply, eq_comm] using h

private theorem middle_det {g : special m d}
    (hg : g.val ∈ (form m d).siegelParabolic (flag m F m)) :
    matrix g.val (.inl none) (.inl none) * matrix g.val (.inr none) (.inr none) -
    matrix g.val (.inl none) (.inr none) * matrix g.val (.inr none) (.inl none) = 1 := by
  let M := (matrix g.val).submatrix (orderEquiv m) (orderEquiv m)
  have hl : M.toBlocks₂₁ = 0 := by
    ext i j
    obtain ⟨h₀, h₁, h₂⟩ := flag_zero (apply_mem_of_mem_siegelParabolic hg (left_mem j))
    rcases i with i | i
    · fin_cases i
      · exact (entry g.val _ (.inl (some j))).trans h₁
      · exact (entry g.val _ (.inl (some j))).trans h₂
    · exact (entry g.val _ (.inl (some j))).trans (h₀ i)
  have hr : M.toBlocks₂₂.toBlocks₂₁ = 0 := by
    ext i j
    fin_cases j
    · exact (entry g.val _ (.inl none)).trans (preserve_right_zero hg (by simp) i)
    · exact (entry g.val _ (.inr none)).trans (preserve_right_zero hg (by simp) i)
  have ho : M.toBlocks₁₁ᵀ * M.toBlocks₂₂.toBlocks₂₂ = 1 := outer_blocks hg
  have ht := congrArg Matrix.det ho
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at ht
  have hM : M.det = 1 := by
    rw [show M.det = (matrix g.val).det from Matrix.det_submatrix_equiv_self _ _,
      matrix, LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
    exact congrArg Units.val (show det m d g.val = 1 from g.property)
  have hc : M.toBlocks₂₂.toBlocks₁₁.det = 1 := by
    rw [block_det M hl, block_det _ hr, mul_left_comm, ht, mul_one] at hM
    exact hM
  rw [Matrix.det_fin_two] at hc
  exact hc

private theorem plane_algebra {a b c e t : F}
    (hd : a * e - b * c = 1) (hn : a * a - t * c * c = 1)
    (ho : a * b - t * c * e = 0) : e = a ∧ b = t * c := by
  constructor
  · linear_combination a * hd - e * hn + c * ho
  · linear_combination t * c * hd - b * hn + a * ho

private theorem mid_image [CharZero F] {g : special m d}
    (hg : g.val ∈ (form m d).siegelParabolic (flag m F m)) {r : F} (hr : r ^ 2 = d.val) :
    g.val.val (mid m r) ∈ completion m r := by
  let u : Space m F := Pi.single (.inl none) 1
  let v : Space m F := Pi.single (.inr none) 1
  let A := g.val.val u
  let B := g.val.val v
  have hu : ∀ i : Fin m, A (.inr (some i)) = 0 := preserve_right_zero hg (by simp [u])
  have hv : ∀ i : Fin m, B (.inr (some i)) = 0 := preserve_right_zero hg (by simp [v])
  have hn : pairing m d A A = pairing m d u u := g.val.property u u
  have ho : pairing m d A B = pairing m d u v := g.val.property u v
  have hd := middle_det hg
  simp_rw [entry] at hd
  have hn' : A (.inl none) * A (.inl none) - d.val * A (.inr none) * A (.inr none) = 1 := by
    apply mul_left_cancel₀ (two_ne_zero (α := F))
    simpa [pairing, hu, u] using hn
  have ho' : A (.inl none) * B (.inl none) - d.val * A (.inr none) * B (.inr none) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := F))
    simpa [pairing, hu, hv, u, v] using ho
  obtain ⟨he, hb⟩ := plane_algebra hd hn' ho'
  have hmid : mid m r = r • u + v := by
    funext i
    rcases i with (_ | j) | (_ | j) <;> simp [mid, u, v]
  rw [mem_completion, hmid, map_add, map_smul]
  change (∀ i : Fin m, (r • A + B) (.inr (some i)) = 0) ∧
    (r • A + B) (.inl none) = r * (r • A + B) (.inr none)
  constructor
  · simp [hu, hv]
  · change B (.inr none) = A (.inl none) at he
    change B (.inl none) = d.val * A (.inr none) at hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, hb, ← hr]
    ring

private theorem eps_completion (d : Fˣ) (r : F) :
    (completion m r).map (epsilon m d).val.toLinearMap = completion m (-r) := by
  have h (t : F) (w : Space m F) (hw : w ∈ completion m t) :
      reflect m F w ∈ completion m (-t) := by
    obtain ⟨hv, hx⟩ := mem_completion.mp hw
    simp [mem_completion, reflect, hv, hx]
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact h r w hw
  · intro w hw
    refine ⟨reflect m F w, ?_, (reflect m F).left_inv w⟩
    simpa using h (-r) w hw

/-- In SO the stabilizer of the last common space fixes each split completion. -/
theorem stabilizes_completion [CharZero F] {g : full m d} (hg : g ∈ special m d)
    (hs : g ∈ (form m d).siegelParabolic (flag m F m)) {r : F} (hr : r ^ 2 = d.val) :
    g ∈ (form m d).siegelParabolic (completion m r) := by
  apply mem_siegelParabolic_of_le
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_add, map_smul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (apply_mem_of_mem_siegelParabolic hs hx))
    (Submodule.smul_mem _ a (mid_image (g := ⟨g, hg⟩) hs hr))

/-- The common flag is fixed by the reflection. Over a split field the reflection
interchanges the two completions, while the special flag stabilizer fixes each. -/
theorem flagStatement : FlagStatement := by
  intro F _ _ m d
  refine ⟨?_, eps_borel, ?_⟩
  · intro k hk
    refine ⟨flag_dim F hk, ?_, eps_flag k⟩
    intro v hv w hw
    obtain ⟨hv₀, hv₁, hv₂⟩ := flag_zero hv
    change pairing m d v w = 0
    simp [pairing, hv₀, hv₁, hv₂, (flag_zero hw).1]
  intro r hr
  refine ⟨?_, ?_, ?_, eps_completion d r, ?_⟩
  · have h : mid m r ∉ flag m F m := by
      intro hv
      have := (flag_zero hv).2.2
      simp [mid] at this
    unfold mid at h
    unfold completion
    rw [Submodule.finrank_sup_span_singleton h, flag_dim F le_rfl]
  · intro v hv w hw
    obtain ⟨hv₀, hv₁⟩ := mem_completion.mp hv
    obtain ⟨hw₀, hw₁⟩ := mem_completion.mp hw
    change pairing m d v w = 0
    simp [pairing, hv₀, hv₁, hw₀, hw₁, ← hr]
    ring
  · intro he
    have h : mid m r ∈ completion m r := by simp [mem_completion, mid]
    rw [he, mem_completion] at h
    have h' : r = -r := by simpa [mid] using h.2
    have hz : r = 0 := by
      apply mul_left_cancel₀ (two_ne_zero (α := F))
      rw [two_mul, mul_zero, ← sub_neg_eq_add, ← h', sub_self]
    exact d.ne_zero (by rw [← hr, hz, zero_pow (by decide : 2 ≠ 0)])
  · intro g hg
    have hs : g.val ∈ (form m d).siegelParabolic (flag m F m) :=
      (borel_iff g).mp hg (Fin.last m)
    exact stabilizes_completion g.property hs hr

end Langlands.Endoscopy.EvenOrthogonal
