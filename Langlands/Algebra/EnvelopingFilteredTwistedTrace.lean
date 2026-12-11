import Langlands.Algebra.EnvelopingTwistedTraceReduction

/-! # Degree bounds for twisted trace relations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type) {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)

/-- Twisted trace relations with the second factor in filtration degree at most `n`. -/
def degreeTwistedTraceRelations (σ : L →ₗ[k] L) (n : ℕ) : Submodule k U :=
  Submodule.span k {a | ∃ (x : L) (u : U), u ∈ degreeFiltration k L n ∧
    ι x * u - u * ι (σ x) = a}

variable (σ : L →ₗ[k] L)

theorem degreeTwistedTraceRelations_mono : Monotone (degreeTwistedTraceRelations k σ) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨x, u, hu, rfl⟩
  exact ⟨x, u, degreeFiltration_mono k L h hu, rfl⟩

theorem degreeTwistedTraceRelations_le (n : ℕ) :
    degreeTwistedTraceRelations k σ n ≤ twistedTraceRelationsOfEndomorphism k σ := by
  apply Submodule.span_mono
  rintro _ ⟨x, u, _, rfl⟩
  exact ⟨x, u, rfl⟩

theorem degreeTwistedTraceRelations_le_degreeFiltration (n : ℕ) :
    degreeTwistedTraceRelations k σ n ≤ degreeFiltration k L (n + 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, u, hu, rfl⟩
  have hι (y : L) : ι y ∈ degreeFiltration k L 1 := by
    rw [degreeFiltration_one]
    exact generator_mem_degreeOne k L y
  exact (degreeFiltration k L (n + 1)).sub_mem
    (by simpa only [Nat.add_comm 1 n] using mul_mem_degreeFiltration k L (hι x) hu)
    (mul_mem_degreeFiltration k L hu (hι (σ x)))

private theorem mul_twistedDifference_mem_bounded {p q : ℕ} {u v : U}
    (hu : u ∈ degreeFiltration k L p) (hv : v ∈ degreeFiltration k L q) (x : L) :
    u * ι (x - σ x) * v ∈
      degreeFiltration k L (p + q) ⊔ degreeTwistedTraceRelations k σ (p + q) := by
  let P := degreeFiltration k L (p + q)
  let R := degreeTwistedTraceRelations k σ (p + q)
  have huv : u * v ∈ P := mul_mem_degreeFiltration k L hu hv
  have hcomm : u * ι (x - σ x) - ι (x - σ x) * u ∈ degreeFiltration k L p := by
    rw [← neg_sub]
    exact (degreeFiltration k L p).neg_mem
      (commutator_degreeOne_mem k L (generator_mem_degreeOne k L _) hu)
  have h₁ : (u * ι (x - σ x) - ι (x - σ x) * u) * v ∈ P :=
    mul_mem_degreeFiltration k L hcomm hv
  have h₂ : (u * v) * ι (σ x) - ι (σ x) * (u * v) ∈ P := by
    rw [← neg_sub]
    exact P.neg_mem (commutator_degreeOne_mem k L (generator_mem_degreeOne k L _) huv)
  have hR : ι x * (u * v) - (u * v) * ι (σ x) ∈ R :=
    Submodule.subset_span ⟨x, u * v, huv, rfl⟩
  have he : u * ι (x - σ x) * v =
      (u * ι (x - σ x) - ι (x - σ x) * u) * v +
      ((u * v) * ι (σ x) - ι (σ x) * (u * v)) +
      (ι x * (u * v) - (u * v) * ι (σ x)) := by
    simp only [map_sub]
    noncomm_ring
  rw [he]
  exact Submodule.mem_sup.mpr ⟨_, P.add_mem h₁ h₂, _, hR, rfl⟩

private theorem word_append_eq (a b : List L) :
    word k L (a ++ b) = word k L a * word k L b := by
  simp [word]

private theorem word_sub_word_map_mem_bounded (p q : L → L)
    (hpq : ∀ x, x - p x = q x - σ (q x)) (a b : List L) :
    word k L (a ++ b) - word k L (a ++ b.map p) ∈ degreeFiltration k L (a.length + b.length - 1) ⊔
      degreeTwistedTraceRelations k σ (a.length + b.length - 1) := by
  induction b generalizing a with
  | nil => simp
  | cons x b ih =>
    let n := a.length + b.length
    let R := degreeFiltration k L n ⊔ degreeTwistedTraceRelations k σ n
    have hfirst :
        word k L (a ++ x :: b) - word k L (a ++ p x :: b) =
          word k L a * ι (x - p x) * word k L b := by
      simp only [word_append_eq, word_cons, map_sub, sub_mul, mul_sub, mul_assoc]
    have h₁ : word k L (a ++ x :: b) - word k L (a ++ p x :: b) ∈ R := by
      rw [hfirst, hpq]
      exact mul_twistedDifference_mem_bounded k σ
        (word_mem_degreeFiltration k L a) (word_mem_degreeFiltration k L b) (q x)
    have h₂ : word k L (a ++ p x :: b) - word k L (a ++ p x :: b.map p) ∈ R := by
      simpa only [R, n, List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton, Nat.add_right_comm a.length 1 b.length, Nat.add_sub_cancel]
        using ih (a ++ [p x])
    simpa only [R, n, List.map_cons, List.length_cons, ← Nat.add_assoc, Nat.add_sub_cancel,
      sub_add_sub_cancel] using R.add_mem h₁ h₂

variable (M : LieSubalgebra k L)

private theorem envelopingInclusion_word_eq (l : List M) :
    envelopingInclusion k M (word k M l) = word k L (l.map Subtype.val) := by
  induction l with
  | nil => simp [word_nil]
  | cons x l ih =>
    rw [word_cons, List.map_cons, word_cons, map_mul, ih]
    have h : envelopingInclusion k M (UniversalEnvelopingAlgebra.ι k x) = ι (x : L) :=
      UniversalEnvelopingAlgebra.lift_ι_apply k ((ι).comp M.incl) x
    rw [h]

/-- In the bounded filtered reduction, a degree-`d` element needs only twisted
relations whose second factor has degree at most `d - 1`. -/
theorem exists_degreeTwistedTraceRepresentative
    (hspan : ∀ x : L, ∃ m : M, ∃ y : L, x - (m : L) = y - σ y)
    {d : ℕ} {u : U} (hu : u ∈ degreeFiltration k L d) :
    ∃ v ∈ degreeFiltration k M d,
      u - envelopingInclusion k M v ∈ degreeTwistedTraceRelations k σ (d - 1) := by
  classical
  choose p q hpq using hspan
  let j := (envelopingInclusion k M).toLinearMap
  let P (n : ℕ) := (degreeFiltration k M n).map j ⊔ degreeTwistedTraceRelations k σ (n - 1)
  have hmono : Monotone P := fun _ _ hab ↦ sup_le_sup
    (Submodule.map_mono (degreeFiltration_mono k M hab))
    (degreeTwistedTraceRelations_mono k σ (Nat.sub_le_sub_right hab 1))
  have hle (n : ℕ) : degreeFiltration k L n ≤ P n := by
    induction n with
    | zero =>
      rw [degreeFiltration_zero]
      intro a ha
      obtain ⟨t, rfl⟩ := Submodule.mem_one.mp ha
      exact (le_sup_left : (degreeFiltration k M 0).map j ≤ P 0)
        ⟨algebraMap k (UniversalEnvelopingAlgebra k M) t,
          algebraMap_mem_degreeFiltration k M t 0, (envelopingInclusion k M).commutes t⟩
    | succ n ih =>
      rw [degreeFiltration_eq_envelopingWordSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      let r := word k M (l.map p)
      have hr : r ∈ degreeFiltration k M (n + 1) :=
        degreeFiltration_mono k M (by simpa only [List.length_map] using hl)
          (word_mem_degreeFiltration k M (l.map p))
      have hlen : l.length - 1 ≤ n := by omega
      have hfull : word k L l - j r ∈
          degreeFiltration k L n ⊔ degreeTwistedTraceRelations k σ n := by
        apply (sup_le_sup (degreeFiltration_mono k L hlen)
          (degreeTwistedTraceRelations_mono k σ hlen))
        simpa [j, r, envelopingInclusion_word_eq, List.map_map, Function.comp_def] using
          word_sub_word_map_mem_bounded k σ (fun x ↦ (p x : L)) q hpq [] l
      have hdiff : word k L l - j r ∈ P (n + 1) :=
        (sup_le (ih.trans (hmono (Nat.le_succ n))) le_sup_right) hfull
      have hrep : j r ∈ P (n + 1) :=
        (le_sup_left : (degreeFiltration k M (n + 1)).map j ≤ P (n + 1)) ⟨r, hr, rfl⟩
      change word k L l ∈ P (n + 1)
      simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hrep
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (hle d hu)
  exact ⟨v, hv, by simpa [j] using hw⟩

end Langlands.Algebra.UniversalEnveloping
