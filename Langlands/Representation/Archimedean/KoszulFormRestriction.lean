import Langlands.Representation.Archimedean.KoszulHarmonicCore
import Langlands.Representation.Archimedean.SpecialLinearGLExtension

/-!
# Restricting alternating forms on `𝔰𝔩_n(ℂ)` to a block of matrix units

Let `ω` be an alternating `i`-form on `𝔰𝔩_n(ℂ)` with values in `W`, and `y` a tuple of `i` index
pairs `(a, b)` with `a`, `b` in different blocks of `A`. Freezing the arguments `E_{y m}` with
`(y m).1 ∉ A` and letting the others vary over the matrix units `E_{ab}`, `a ∈ A`, `b ∉ A`,
gives an alternating function `z ↦ ω (slotTuple A S y z)` of `#S` index pairs supported on these
pairs, `S` the set of slots with `(y m).1 ∈ A`.
Let `proj` keep the basis units of `A × Aᶜ` and kill those of `Aᶜ × A`. If the differential
defined using `σ ∘ proj` and the slotwise contraction of `ω` vanish, the restricted function
satisfies the corresponding equations of `IsRegularWeightFamily.mem_isoSum_of_harmonic`. Hence
`ω (E_{y 0}, …, E_{y (i-1)}) ∈ isoSum A f l #S` for the extension
`f = glExtension σ c` when `IsRegularWeightFamily f l` holds
(`IsRegularWeightFamily.mem_isoSum_of_alternating`).
-/

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Removing an argument of an alternating map -/

section RemoveNth

variable {n : ℕ} {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {i : ℕ}

omit [AddCommGroup M] [Module ℂ M] in
theorem removeNth_zero_cons (v : M) (X : Fin i → M) :
    Fin.removeNth 0 (Fin.cons v X : Fin (i + 1) → M) = X := by
  funext k
  simp [Fin.removeNth]

/-- Removing the argument `m + 1` of `(v, X)` and moving `v` into slot `m` changes the value of an
alternating map by the sign `(-1)^m` of a cycle. -/
theorem alternatingMap_apply_removeNth_succ_cons (ω : M [⋀^Fin i]→ₗ[ℂ] N) (m : Fin i) (v : M)
    (X : Fin i → M) :
    ω (Fin.removeNth m.succ (Fin.cons v X : Fin (i + 1) → M)) =
      ((-1 : ℤ) ^ (m : ℕ)) • ω (update X m v) := by
  cases i with
  | zero => exact m.elim0
  | succ i =>
    have h1 : Fin.removeNth m.succ (Fin.cons v X : Fin (i + 2) → M) =
        update X m v ∘ (Fin.cycleRange m).symm := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Fin.removeNth, Fin.cycleRange_symm_zero]
      · simp [Fin.removeNth, Fin.cycleRange_symm_succ, Fin.succAbove_ne]
    rw [h1, ω.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def]
    simp

/-- For a linear endomorphism `proj` and an alternating form `ω` closed for the signed sum
`x ↦ ∑_j (-1)^j proj(x_j) · ω(x_0, …, x̂_j, …)`, the operator of `proj v` on `ω X` is the sum of
the operators of the `proj (X m)` on the forms with `v` in slot `m`. -/
theorem apply_proj_eq_sum_update {σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ N}
    (proj : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ) (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] N)
    (hd : ∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) • σ (proj (x j)) (ω (Fin.removeNth j x)) = 0)
    (v : sl (Fin n) ℂ) (X : Fin i → sl (Fin n) ℂ) :
    σ (proj v) (ω X) = ∑ m, σ (proj (X m)) (ω (update X m v)) := by
  have h0 := hd (Fin.cons v X)
  rw [Fin.sum_univ_succ, Fin.cons_zero, removeNth_zero_cons, Fin.val_zero, pow_zero,
    one_smul] at h0
  have h1 : ∀ m : Fin i, ((-1 : ℤ) ^ (m.succ : ℕ)) •
      σ (proj ((Fin.cons v X : Fin (i + 1) → sl (Fin n) ℂ) m.succ))
        (ω (Fin.removeNth m.succ (Fin.cons v X : Fin (i + 1) → sl (Fin n) ℂ))) =
      -σ (proj (X m)) (ω (update X m v)) := by
    intro m
    have hodd : Odd ((m : ℕ) + 1 + m) := ⟨m, by ring⟩
    rw [Fin.cons_succ, alternatingMap_apply_removeNth_succ_cons, map_zsmul, smul_smul, ← pow_add,
      Fin.val_succ, hodd.neg_one_pow, neg_smul, one_smul]
  simp only [h1, sum_neg_distrib] at h0
  rwa [← sub_eq_add_neg, sub_eq_zero] at h0

end RemoveNth

/-! ## Block restriction of tuples -/

section SlotTuple

variable {n i : ℕ}

/-- The matrix unit `E_{ab}` for a pair `(a, b)` with `a ∈ A`, `b ∉ A`, and `0` for the other
pairs. -/
noncomputable def blockUnit (A : Finset (Fin n)) (β : Fin n × Fin n) : sl (Fin n) ℂ :=
  if β.1 ∈ A ∧ β.2 ∉ A then slMatrixUnit n β.1 β.2 else 0

theorem blockUnit_of_mem {A : Finset (Fin n)} {β : Fin n × Fin n} (h : β.1 ∈ A ∧ β.2 ∉ A) :
    blockUnit A β = slMatrixUnit n β.1 β.2 :=
  ite_eq_left h

theorem blockUnit_of_not_mem {A : Finset (Fin n)} {β : Fin n × Fin n}
    (h : ¬(β.1 ∈ A ∧ β.2 ∉ A)) : blockUnit A β = 0 :=
  ite_eq_right h

/-- The tuple with the entries `blockUnit A (z (κ m))` in the slots `m ∈ S`, numbered by
`κ = S.equivFin`, and the matrix units `E_{y m}` in the other slots. -/
noncomputable def slotTuple (A : Finset (Fin n)) (S : Finset (Fin i)) (y : Fin i → Fin n × Fin n)
    (z : Fin #S → Fin n × Fin n) : Fin i → sl (Fin n) ℂ :=
  fun m => if h : m ∈ S then blockUnit A (z (S.equivFin ⟨m, h⟩))
    else slMatrixUnit n (y m).1 (y m).2

variable {A : Finset (Fin n)} {S : Finset (Fin i)} {y : Fin i → Fin n × Fin n}

theorem slotTuple_coe (z : Fin #S → Fin n × Fin n) (s : S) :
    slotTuple A S y z s = blockUnit A (z (S.equivFin s)) :=
  dite_eq_left s.2

theorem slotTuple_of_not_mem (z : Fin #S → Fin n × Fin n) {m : Fin i} (h : m ∉ S) :
    slotTuple A S y z m = slMatrixUnit n (y m).1 (y m).2 :=
  dite_eq_right h

theorem slotTuple_comp_perm (z : Fin #S → Fin n × Fin n) (π : Equiv.Perm (Fin #S)) :
    slotTuple A S y (z ∘ π) =
      slotTuple A S y z ∘ Equiv.Perm.ofSubtype (S.equivFin.symm.permCongr π) := by
  funext m
  by_cases h : m ∈ S
  · obtain ⟨s, rfl⟩ : ∃ s : S, (s : Fin i) = m := ⟨⟨m, h⟩, rfl⟩
    rw [comp_apply, Equiv.Perm.ofSubtype_apply_of_mem _ s.2, slotTuple_coe, slotTuple_coe]
    simp only [comp_apply, Equiv.permCongr_apply, Equiv.symm_symm, Subtype.coe_eta,
      Equiv.apply_symm_apply]
  · rw [comp_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ h, slotTuple_of_not_mem _ h,
      slotTuple_of_not_mem _ h]

theorem slotTuple_update (z : Fin #S → Fin n × Fin n) (k : Fin #S) {a b : Fin n}
    (hab : a ∈ A ∧ b ∉ A) :
    slotTuple A S y (update z k (a, b)) =
      update (slotTuple A S y z) (S.equivFin.symm k : Fin i) (slMatrixUnit n a b) := by
  funext m
  by_cases h : m ∈ S
  · obtain ⟨s, rfl⟩ : ∃ s : S, (s : Fin i) = m := ⟨⟨m, h⟩, rfl⟩
    rw [slotTuple_coe]
    by_cases hs : s = S.equivFin.symm k
    · subst hs
      rw [Equiv.apply_symm_apply, update_self, update_self, blockUnit_of_mem (β := (a, b)) hab]
    · have h1 : S.equivFin s ≠ k := fun h' => hs (by rw [← h', Equiv.symm_apply_apply])
      have h2 : (s : Fin i) ≠ S.equivFin.symm k := fun h' => hs (Subtype.ext h')
      rw [update_of_ne h1, update_of_ne h2, slotTuple_coe]
  · have h2 : m ≠ S.equivFin.symm k := fun h' => h (h' ▸ (S.equivFin.symm k).2)
    rw [slotTuple_of_not_mem _ h, update_of_ne h2, slotTuple_of_not_mem _ h]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem isAltForm_slotTuple (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W) :
    IsAltForm (fun z : Fin #S → Fin n × Fin n => ω (slotTuple A S y z)) := by
  intro π z
  show ω (slotTuple A S y (z ∘ π)) = _ • ω (slotTuple A S y z)
  rw [slotTuple_comp_perm, ω.map_perm, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr,
    Units.smul_def]

theorem isBlockSupported_slotTuple (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W) :
    IsBlockSupported A (fun z : Fin #S → Fin n × Fin n => ω (slotTuple A S y z)) := by
  intro z k hk
  show ω (slotTuple A S y z) = 0
  refine ω.map_coord_zero (S.equivFin.symm k : Fin i) ?_
  rw [slotTuple_coe, Equiv.apply_symm_apply, blockUnit_of_not_mem hk]

end SlotTuple

/-! ## Closedness of the restricted forms -/

section Closed

variable {n i : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W} {A : Finset (Fin n)} {S : Finset (Fin i)}
  {y : Fin i → Fin n × Fin n}

theorem ne_of_mem_of_not_mem' {a b : Fin n} (hab : a ∈ A ∧ b ∉ A) : a ≠ b :=
  fun h => hab.2 (h ▸ hab.1)

theorem not_sameBlock_of_mem {a b : Fin n} (hab : a ∈ A ∧ b ∉ A) : ¬ SameBlock A a b :=
  fun h => hab.2 (h.mp hab.1)

/-- The closedness condition `hd` of `IsGLFamily.kostantOp_formOp_eq` for the restricted form. -/
theorem glExtension_apply_slotTuple (c : ℂ) (proj : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ)
    (hproj : ∀ a b, ¬ SameBlock A a b →
      proj (slMatrixUnit n a b) = if a ∈ A ∧ b ∉ A then slMatrixUnit n a b else 0)
    (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W)
    (hd : ∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) • σ (proj (x j)) (ω (Fin.removeNth j x)) = 0)
    (hS : ∀ m, m ∈ S ↔ (y m).1 ∈ A ∧ (y m).2 ∉ A) (hy : ∀ m, ¬ SameBlock A (y m).1 (y m).2)
    (a b : Fin n) (ha : a ∈ A) (hb : b ∉ A) (z : Fin #S → Fin n × Fin n)
    (hz : ∀ k, (z k).1 ∈ A ∧ (z k).2 ∉ A) :
    glExtension σ c a b (ω (slotTuple A S y z)) =
      ∑ k, glExtension σ c (z k).1 (z k).2 (ω (slotTuple A S y (update z k (a, b)))) := by
  have hab : a ∈ A ∧ b ∉ A := ⟨ha, hb⟩
  have hpv : proj (slMatrixUnit n a b) = slMatrixUnit n a b := by
    rw [hproj a b (not_sameBlock_of_mem hab), ite_eq_left hab]
  rw [glExtension_of_ne σ c (ne_of_mem_of_not_mem' hab)]
  conv_lhs => rw [← hpv]
  rw [apply_proj_eq_sum_update proj ω hd,
    ← sum_add_sum_compl S, sum_eq_zero (s := Sᶜ) (fun m hm => ?_), add_zero, ← sum_coe_sort S,
    ← Equiv.sum_comp S.equivFin.symm]
  · refine sum_congr rfl fun k _ => ?_
    rw [slotTuple_coe, Equiv.apply_symm_apply, blockUnit_of_mem (hz k),
      hproj _ _ (not_sameBlock_of_mem (hz k)), ite_eq_left (hz k),
      ← glExtension_of_ne σ c (ne_of_mem_of_not_mem' (hz k)), slotTuple_update z k hab]
  · have hm' : m ∉ S := mem_compl.mp hm
    rw [slotTuple_of_not_mem _ hm', hproj _ _ (hy m), ite_eq_right ((hS m).not.mp hm'),
      map_zero, LinearMap.zero_apply]

/-- The closedness condition `hd'` of `IsGLFamily.kostantOp_formOp_eq` for the restricted
form. -/
theorem sum_glExtension_slotTuple_update (c : ℂ) (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W)
    (hd' : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then
        σ (slMatrixUnit n b a) (ω (update x m (slMatrixUnit n a b))) else 0) = 0)
    (z : Fin #S → Fin n × Fin n) (k : Fin #S) :
    ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then
      glExtension σ c b a (ω (slotTuple A S y (update z k (a, b)))) else 0) = 0 := by
  refine Eq.trans ?_ (hd' (slotTuple A S y z) (S.equivFin.symm k))
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a ∈ A ∧ b ∉ A
  · rw [ite_eq_left hab, ite_eq_left hab, glExtension_of_ne σ c (ne_of_mem_of_not_mem' hab).symm,
      slotTuple_update z k hab]
  · rw [ite_eq_right hab, ite_eq_right hab]

end Closed

/-! ## Values of closed alternating forms -/

section Values

variable {n i : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W} {c : ℂ} {l : Fin n → ℤ}

/-- **Values of closed alternating forms on matrix units.** Suppose `IsRegularWeightFamily
(glExtension σ c) l` holds and `ω` is an alternating `i`-form on `𝔰𝔩_n(ℂ)`. Let `proj` keep
the `E_{ab}` with `a ∈ A`, `b ∉ A` and kill the corresponding `E_{ba}`. If the differential
defined using `σ ∘ proj` and the slotwise contraction of `ω` vanish, then for every tuple
`y` of index pairs in different blocks, `ω (E_{y 0}, …, E_{y (i-1)})` lies in
`isoSum A (glExtension σ c) l r`, where `r` is the number of slots `m` with `(y m).1 ∈ A`. -/
theorem IsRegularWeightFamily.mem_isoSum_of_alternating
    (hf : IsRegularWeightFamily (glExtension σ c) l) (A : Finset (Fin n))
    (proj : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ)
    (hproj : ∀ a b, ¬ SameBlock A a b →
      proj (slMatrixUnit n a b) = if a ∈ A ∧ b ∉ A then slMatrixUnit n a b else 0)
    (ω : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W)
    (hd : ∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) • σ (proj (x j)) (ω (Fin.removeNth j x)) = 0)
    (hd' : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then
        σ (slMatrixUnit n b a) (ω (update x m (slMatrixUnit n a b))) else 0) = 0)
    (y : Fin i → Fin n × Fin n) (hy : ∀ m, ¬ SameBlock A (y m).1 (y m).2) :
    ω (fun m => slMatrixUnit n (y m).1 (y m).2) ∈
      isoSum A (glExtension σ c) l #{m | (y m).1 ∈ A ∧ (y m).2 ∉ A} := by
  set S : Finset (Fin i) := {m | (y m).1 ∈ A ∧ (y m).2 ∉ A} with hSdef
  have hS : ∀ m, m ∈ S ↔ (y m).1 ∈ A ∧ (y m).2 ∉ A := fun m => by simp [S]
  have h0 : slotTuple A S y (fun k => y (S.equivFin.symm k)) =
      fun m => slMatrixUnit n (y m).1 (y m).2 := by
    funext m
    by_cases h : m ∈ S
    · obtain ⟨s, rfl⟩ : ∃ s : S, (s : Fin i) = m := ⟨⟨m, h⟩, rfl⟩
      rw [slotTuple_coe, Equiv.symm_apply_apply, blockUnit_of_mem ((hS s).mp s.2)]
    · exact slotTuple_of_not_mem _ h
  rw [← h0]
  exact hf.mem_isoSum_of_harmonic (g := fun z => ω (slotTuple A S y z)) (isAltForm_slotTuple ω)
    (isBlockSupported_slotTuple ω)
    (fun a b ha hb z hz => glExtension_apply_slotTuple c proj hproj ω hd hS hy a b ha hb z hz)
    (fun z k => sum_glExtension_slotTuple_update c ω hd' z k) _

end Values

end Langlands.Archimedean
