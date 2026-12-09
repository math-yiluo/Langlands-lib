import Langlands.Algebra.FilteredSymmetricAlgebraSymmetrization

/-! # Filtered reduction for twisted traces on enveloping algebras -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type) {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)

/-- Linear relations annihilated by any functional with twisted cyclicity
on the Lie generators. -/
def twistedTraceRelationsOfEndomorphism (σ : L →ₗ[k] L) : Submodule k U :=
  Submodule.span k {a | ∃ x : L, ∃ u : U, ι x * u - u * ι (σ x) = a}

/-- A twisted cyclic functional kills the submodule of twisted trace relations. -/
theorem twistedTraceRelationsOfEndomorphism_le_ker {σ : L →ₗ[k] L} {V : Type*}
    [AddCommGroup V] [Module k V] (F : U →ₗ[k] V)
    (hF : ∀ (x : L) (u : U), F (ι x * u) = F (u * ι (σ x))) :
    twistedTraceRelationsOfEndomorphism k σ ≤ LinearMap.ker F := by
  apply Submodule.span_le.mpr
  rintro a ⟨x, u, rfl⟩
  change F (ι x * u - u * ι (σ x)) = 0
  rw [map_sub, hF, sub_self]

variable (σ : L →ₗ[k] L)

private theorem mul_twistedDifference_mem {p q : ℕ} {u v : U}
    (hu : u ∈ degreeFiltration k L p) (hv : v ∈ degreeFiltration k L q) (x : L) :
    u * ι (x - σ x) * v ∈
      degreeFiltration k L (p + q) ⊔ twistedTraceRelationsOfEndomorphism k σ := by
  let P := degreeFiltration k L (p + q)
  let R := twistedTraceRelationsOfEndomorphism k σ
  have hcomm : u * ι (x - σ x) - ι (x - σ x) * u ∈ degreeFiltration k L p := by
    rw [← neg_sub]
    exact (degreeFiltration k L p).neg_mem
      (commutator_degreeOne_mem k L (generator_mem_degreeOne k L _) hu)
  have h₁ : (u * ι (x - σ x) - ι (x - σ x) * u) * v ∈ P :=
    mul_mem_degreeFiltration k L hcomm hv
  have h₂ : (u * v) * ι (σ x) - ι (σ x) * (u * v) ∈ P := by
    rw [← neg_sub]
    exact P.neg_mem (commutator_degreeOne_mem k L (generator_mem_degreeOne k L _)
      (mul_mem_degreeFiltration k L hu hv))
  have hR : ι x * (u * v) - (u * v) * ι (σ x) ∈ R :=
    Submodule.subset_span ⟨x, u * v, rfl⟩
  have he : u * ι (x - σ x) * v =
      (u * ι (x - σ x) - ι (x - σ x) * u) * v +
      ((u * v) * ι (σ x) - ι (σ x) * (u * v)) +
      (ι x * (u * v) - (u * v) * ι (σ x)) := by
    simp only [map_sub]
    noncomm_ring
  rw [he]
  exact Submodule.mem_sup.mpr ⟨_, P.add_mem h₁ h₂, _, hR, rfl⟩

private theorem word_append (a b : List L) :
    word k L (a ++ b) = word k L a * word k L b := by
  simp [word]

private theorem word_sub_word_map_mem (p q : L → L)
    (hpq : ∀ x, x - p x = q x - σ (q x)) (a b : List L) :
    word k L (a ++ b) - word k L (a ++ b.map p) ∈
      degreeFiltration k L (a.length + b.length - 1) ⊔ twistedTraceRelationsOfEndomorphism k σ := by
  induction b generalizing a with
  | nil => simp
  | cons x b ih =>
    have hfirst :
        word k L (a ++ x :: b) - word k L (a ++ p x :: b) =
          word k L a * ι (x - p x) * word k L b := by
      simp only [word_append, word_cons, map_sub, sub_mul, mul_sub, mul_assoc]
    have h₁ : word k L (a ++ x :: b) - word k L (a ++ p x :: b) ∈
        degreeFiltration k L (a.length + b.length) ⊔ twistedTraceRelationsOfEndomorphism k σ := by
      rw [hfirst, hpq]
      apply mul_twistedDifference_mem k σ <;>
        rw [degreeFiltration_eq_envelopingWordSpan] <;> exact word_mem_envelopingWordSpan k L _ le_rfl
    have h₂ : word k L (a ++ p x :: b) - word k L (a ++ p x :: b.map p) ∈
        degreeFiltration k L (a.length + b.length) ⊔ twistedTraceRelationsOfEndomorphism k σ := by
      simpa only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
        Nat.add_right_comm a.length 1 b.length, Nat.add_sub_cancel] using ih (a ++ [p x])
    simpa only [List.map_cons, List.length_cons, ← Nat.add_assoc, Nat.add_sub_cancel,
      sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂

variable (M : LieSubalgebra k L)

/-- The enveloping algebra map induced by a Lie subalgebra inclusion. -/
def envelopingInclusion : UniversalEnvelopingAlgebra k M →ₐ[k] U :=
  UniversalEnvelopingAlgebra.lift k ((ι).comp M.incl)

private theorem envelopingInclusion_word (l : List M) :
    envelopingInclusion k M (word k M l) = word k L (l.map Subtype.val) := by
  induction l with
  | nil => simp [word_nil]
  | cons x l ih =>
    rw [word_cons, List.map_cons, word_cons, map_mul, ih]
    have h : envelopingInclusion k M (UniversalEnvelopingAlgebra.ι k x) = ι (x : L) :=
      UniversalEnvelopingAlgebra.lift_ι_apply k ((ι).comp M.incl) x
    rw [h]

/-- If the Lie subalgebra and the image of the twisted difference span the
Lie algebra, every filtered enveloping element has a representative in the
same filtration of the subalgebra modulo the twisted trace relations. -/
theorem exists_filteredTwistedTraceRepresentative
    (hspan : ∀ x : L, ∃ m : M, ∃ y : L, x - (m : L) = y - σ y)
    {d : ℕ} {u : U} (hu : u ∈ degreeFiltration k L d) :
    ∃ v ∈ degreeFiltration k M d,
      u - envelopingInclusion k M v ∈ twistedTraceRelationsOfEndomorphism k σ := by
  classical
  choose p q hpq using hspan
  let j := (envelopingInclusion k M).toLinearMap
  let R := twistedTraceRelationsOfEndomorphism k σ
  let P (n : ℕ) := (degreeFiltration k M n).map j ⊔ R
  have hmono : Monotone P := fun _ _ hab ↦ sup_le_sup_right
    (Submodule.map_mono (degreeFiltration_mono k M hab)) _
  have hle (n : ℕ) : degreeFiltration k L n ≤ P n := by
    induction n with
    | zero =>
      rw [degreeFiltration_eq_envelopingWordSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst l
      apply (le_sup_left : (degreeFiltration k M 0).map j ≤ P 0)
      refine ⟨1, ?_, by simp [j, word_nil]⟩
      change (1 : UniversalEnvelopingAlgebra k M) ∈ degreeFiltration k M 0
      simpa only [map_one] using algebraMap_mem_degreeFiltration k M 1 0
    | succ n ih =>
      rw [degreeFiltration_eq_envelopingWordSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨l, hl, rfl⟩
      let r := word k M (l.map p)
      have hr : r ∈ degreeFiltration k M (n + 1) := by
        rw [degreeFiltration_eq_envelopingWordSpan]
        exact word_mem_envelopingWordSpan k M _ (by simpa only [List.length_map] using hl)
      have hfull : word k L l - j r ∈ degreeFiltration k L n ⊔ R := by
        apply (sup_le_sup_right (degreeFiltration_mono k L (show l.length - 1 ≤ n by omega)) R)
        simpa [j, r, envelopingInclusion_word, List.map_map, Function.comp_def] using
          word_sub_word_map_mem k σ (fun x ↦ (p x : L)) q hpq [] l
      have hdiff : word k L l - j r ∈ P (n + 1) :=
        (sup_le (ih.trans (hmono (Nat.le_succ n))) le_sup_right) hfull
      have hrep : j r ∈ P (n + 1) :=
        (le_sup_left : (degreeFiltration k M (n + 1)).map j ≤ P (n + 1)) ⟨r, hr, rfl⟩
      change word k L l ∈ P (n + 1)
      simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hrep
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (hle d hu)
  exact ⟨v, hv, by simpa [j] using hw⟩

end Langlands.Algebra.UniversalEnveloping
