import Langlands.Stabilization.Local.WeightedReal.Separation
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic

/-! # Lines separating the roots of one lattice class -/

noncomputable section

open Langlands.Stabilization.Local.Weighted.Expansions
open Langlands.Endoscopy.Weighted.LogGerm (Permitted)

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

variable {I : Type} {S : Finset (I → ℤ)} {n : ℕ}
  {J : Submodule ℤ (I → ℤ)} {s : ℝ}

private lemma lattice_coefficient {α : Fin n → I → ℤ} (ha : Permitted S α)
    {β : I → ℤ} (hb : β ∈ lattice α) {i : Fin n} {r : ℝ}
    (h : ∀ k, (β k : ℝ) = r * (α i k : ℝ)) : ∃ m : ℤ, (m : ℝ) = r := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hb
  let v : Fin n → I → ℝ := fun j k => (α j k : ℝ)
  have he : ∑ j, (c j : ℝ) • v j = ∑ j, (if j = i then r else 0) • v j := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (f := fun j => (if j = i then r else 0) • v j) (by intros; simp_all)]
    ext k
    have hh := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_true]
    rw [← h k, ← hh]
    push_cast
    rfl
  exact ⟨c i, by simpa using Fintype.linearIndependent_iffₛ.mp ha.2 _ _ he i⟩

/-- Two proportional members of bases of the same lattice differ by sign. -/
lemma signed_of_proportional {α β : Fin n → I → ℤ} (ha : Permitted S α)
    (hb : Permitted S β) (hj : lattice α = lattice β) {i j : Fin n} {r : ℝ}
    (hr : r ≠ 0) (h : ∀ k, (β j k : ℝ) = r * (α i k : ℝ)) :
    β j = α i ∨ β j = -α i := by
  obtain ⟨m, hm⟩ := lattice_coefficient ha (β := β j)
    (hj.symm ▸ Submodule.subset_span (Set.mem_range_self j)) h
  obtain ⟨l, hl⟩ := lattice_coefficient hb (β := α i) (i := j) (r := r⁻¹)
    (hj ▸ Submodule.subset_span (Set.mem_range_self i)) (fun k => by rw [h k, inv_mul_cancel_left₀ hr])
  have he : m * l = 1 := by
    have : (m : ℝ) * (l : ℝ) = 1 := by rw [hm, hl, mul_inv_cancel₀ hr]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl
  · left
    ext k
    have he := h k
    rw [← hm] at he
    simpa using he
  · right
    ext k
    have he := h k
    rw [← hm] at he
    simp at he
    exact_mod_cast he

variable [Fintype I]

/-- The linear functional giving the exponent of a character. -/
def rootForm (s : ℝ) (α : I → ℤ) : Module.Dual ℝ (EuclideanSpace ℝ I) where
  toFun := pairing s α
  map_add' H X := by simp [pairing, mul_add, Finset.sum_add_distrib]
  map_smul' t H := by
    simp only [pairing, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm t, Finset.mul_sum _ _ t]
    apply congrArg (s * ·)
    apply Finset.sum_congr rfl
    intros
    ring

private lemma form_unit [DecidableEq I] (α : I → ℤ) (k : I) :
    rootForm s α (WithLp.toLp 2 (fun j => if j = k then (1 : ℝ) else 0)) =
    s * (α k : ℝ) := by
  change pairing s α _ = _
  simp [pairing, mul_ite]

/-- A direction avoiding all root hyperplanes. -/
lemma exists_direction (hs : s ≠ 0) (hS : (0 : I → ℤ) ∉ S) :
    ∃ W : EuclideanSpace ℝ I, ∀ α ∈ S, pairing s α W ≠ 0 := by
  classical
  have hv (α : S) : ∃ W, rootForm s α.val W ≠ 0 := by
    have hn : α.val ≠ 0 := fun h => hS (h ▸ α.property)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
    refine ⟨WithLp.toLp 2 (fun j => if j = k then (1 : ℝ) else 0), ?_⟩
    rw [form_unit]
    exact mul_ne_zero hs (by exact_mod_cast hk)
  obtain ⟨W, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists _ hv
  exact ⟨W, fun α ha => hw ⟨α, ha⟩⟩

/-- The zero of the restricted form on the line `H + t • W`. -/
def pole (s : ℝ) (H W : EuclideanSpace ℝ I) (α : I → ℤ) : ℝ :=
  -(pairing s α H / pairing s α W)

/-- Pick the origin of a line of fixed regular direction, separating every
pair of nonproportional forms in `S`. -/
lemma exists_origin (hs : s ≠ 0) {W : EuclideanSpace ℝ I}
    (hw : ∀ α ∈ S, pairing s α W ≠ 0) :
    ∃ H : EuclideanSpace ℝ I, ∀ α ∈ S, ∀ β ∈ S,
      pole s H W α = pole s H W β →
        ∃ r : ℝ, r ≠ 0 ∧ ∀ k, (β k : ℝ) = r * (α k : ℝ) := by
  classical
  let L := fun α : I → ℤ => (pairing s α W)⁻¹ • rootForm s α
  let T := {ab : S × S // L ab.1.val ≠ L ab.2.val}
  let d := fun t : T => L t.val.1.val - L t.val.2.val
  have hd (t : T) : ∃ X, d t X ≠ 0 := by
    by_contra! h
    exact t.property (sub_eq_zero.mp (show d t = 0 from LinearMap.ext h))
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists d hd
  refine ⟨H, fun α ha β hb he => ?_⟩
  have hl : L α = L β := by
    by_contra hn
    apply hH ⟨(⟨α, ha⟩, ⟨β, hb⟩), hn⟩
    change (pairing s α W)⁻¹ * pairing s α H - (pairing s β W)⁻¹ * pairing s β H = 0
    exact sub_eq_zero.mpr (by simpa [pole, div_eq_inv_mul] using he)
  refine ⟨pairing s β W / pairing s α W, div_ne_zero (hw β hb) (hw α ha), fun k => ?_⟩
  have h := LinearMap.congr_fun hl (WithLp.toLp 2 (fun j => if j = k then (1 : ℝ) else 0))
  simp only [L, LinearMap.smul_apply, smul_eq_mul, form_unit] at h
  have ha' := hw α ha
  have hb' := hw β hb
  field_simp at h ⊢
  linear_combination -h

/-- Roots occurring in the specified lattice class. -/
def occurs (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) (a : I → ℤ) : Prop :=
  ∃ α : Fin n → I → ℤ, Permitted S α ∧ lattice α = J ∧ ∃ i, α i = a

/-- One line works for every list in a given lattice class. -/
theorem exists_separating_line (hs : s ≠ 0) (hS : (0 : I → ℤ) ∉ S)
    (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    ∃ H W : EuclideanSpace ℝ I, (∀ α ∈ S, pairing s α W ≠ 0) ∧
      (∀ α : Fin n → I → ℤ, Permitted S α → Function.Injective (pole s H W ∘ α)) ∧
      ∀ a b, occurs S n J a → occurs S n J b → pole s H W a = pole s H W b →
        b = a ∨ b = -a := by
  obtain ⟨W, hw⟩ := exists_direction hs hS
  obtain ⟨H, hH⟩ := exists_origin hs hw
  refine ⟨H, W, hw, ?_, ?_⟩
  · intro α ha i j he
    obtain ⟨r, _, hr⟩ := hH _ (ha.1 i) _ (ha.1 j) he
    let v : Fin n → I → ℝ := fun i k => (α i k : ℝ)
    have h : ∑ k, (if k = j then (1 : ℝ) else 0) • v k =
        ∑ k, (if k = i then r else 0) • v k := by
      simp [ite_smul, Finset.sum_ite_eq']
      exact funext hr
    by_contra hij
    have := Fintype.linearIndependent_iffₛ.mp ha.2 _ _ h j
    simp [Ne.symm hij] at this
  · rintro _ _ ⟨α, ha, hj, i, rfl⟩ ⟨β, hb, hk, j, rfl⟩ he
    obtain ⟨r, hr, hh⟩ := hH _ (ha.1 i) _ (hb.1 j) he
    exact signed_of_proportional ha hb (hj.trans hk.symm) hr hh

end Langlands.Stabilization.Local.WeightedReal.Separation
