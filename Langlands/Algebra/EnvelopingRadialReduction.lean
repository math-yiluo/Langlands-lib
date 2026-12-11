import Langlands.Algebra.UniversalEnvelopingWordSpan
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Pi

/-! # Filtered radial reduction in the enveloping algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

universe u v w

variable (k : Type u) (L : Type v) [CommRing k] [LieRing L] [LieAlgebra k L] {Ω : Type w}

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "gen" => (UniversalEnvelopingAlgebra.ι k (L := L))
local notation "constant" => (LinearMap.const (R := k) (ι := Ω) (M₂ := U))

variable (θ : Ω → AlgEquiv k (UniversalEnvelopingAlgebra k L) (UniversalEnvelopingAlgebra k L))
  (B : Subalgebra k (Ω → k)) (A K : Set L)

/-- The first block of a radial word is conjugated and the other blocks are unchanged. -/
def radialWord (l t r : List L) (a : Ω) : U :=
  θ a (word k L l) * word k L t * word k L r

/-- The span of radial words with coefficients in `B`, of total length at most `n` and
split length at most `s`. The outer blocks use letters in `K` and the middle block
uses letters in `A`. -/
def radialWordFiltration (n s : ℕ) : Submodule k (Ω → U) :=
  Submodule.span k {f | ∃ b : B, ∃ l t r : List L,
    (∀ x ∈ l, x ∈ K) ∧ (∀ x ∈ t, x ∈ A) ∧ (∀ x ∈ r, x ∈ K) ∧
    l.length + t.length + r.length ≤ n ∧ t.length ≤ s ∧
    f = fun a => b.val a • radialWord k L θ l t r a}

local notation "F" => radialWordFiltration k L θ B A K

theorem radialWordFiltration_mono {n s n' s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') :
    F n s ≤ F n' s' := by
  apply Submodule.span_mono
  rintro f ⟨b, l, t, r, hl, ht, hr, hlen, hsplit, rfl⟩
  exact ⟨b, l, t, r, hl, ht, hr, hlen.trans hn, hsplit.trans hs, rfl⟩

theorem radialWord_mem_filtration {n s : ℕ} (b : B) (l t r : List L)
    (hl : ∀ x ∈ l, x ∈ K) (ht : ∀ x ∈ t, x ∈ A) (hr : ∀ x ∈ r, x ∈ K)
    (hn : l.length + t.length + r.length ≤ n) (hs : t.length ≤ s) :
    (fun a => b.val a • radialWord k L θ l t r a) ∈ F n s :=
  Submodule.subset_span ⟨b, l, t, r, hl, ht, hr, hn, hs, rfl⟩

theorem smul_mem_radialWordFiltration {n s : ℕ} (b : B) {f : Ω → U} (hf : f ∈ F n s) :
    (fun a => b.val a • f a) ∈ F n s := by
  let m : (Ω → U) →ₗ[k] Ω → U :=
    LinearMap.pi fun a => (b.val a • LinearMap.id).comp (LinearMap.proj a)
  change f ∈ (F n s).comap m
  refine Submodule.span_le.mpr ?_ hf
  rintro _ ⟨c, l, t, r, hl, ht, hr, hn, hs, rfl⟩
  have h := radialWord_mem_filtration k L θ B A K (b * c) l t r hl ht hr hn hs
  change (fun a => b.val a • c.val a • radialWord k L θ l t r a) ∈ F n s
  simpa only [Subalgebra.coe_mul, Pi.mul_apply, mul_smul] using h

theorem conj_gen_mul_mem_radialWordFiltration {n s : ℕ} {x : L} (hx : x ∈ K)
    {f : Ω → U} (hf : f ∈ F n s) :
    (fun a => θ a (gen x) * f a) ∈ F (n + 1) s := by
  let m := LinearMap.mulLeft k (fun a => θ a (gen x))
  change f ∈ (F (n + 1) s).comap m
  refine Submodule.span_le.mpr ?_ hf
  rintro _ ⟨b, l, t, r, hl, ht, hr, hn, hs, rfl⟩
  have hl' : ∀ y ∈ x :: l, y ∈ K := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hn' : (x :: l).length + t.length + r.length ≤ n + 1 := by
    simp only [List.length_cons]
    omega
  have h := radialWord_mem_filtration k L θ B A K b (x :: l) t r hl' ht hr hn' hs
  change (fun a => θ a (gen x) * (b.val a • radialWord k L θ l t r a)) ∈ F (n + 1) s
  simpa only [radialWord, word_cons, map_mul, mul_smul_comm, mul_assoc] using h

theorem mul_gen_mem_radialWordFiltration {n s : ℕ} {x : L} (hx : x ∈ K)
    {f : Ω → U} (hf : f ∈ F n s) :
    (fun a => f a * gen x) ∈ F (n + 1) s := by
  let m := LinearMap.mulRight k (fun _ : Ω => gen x)
  change f ∈ (F (n + 1) s).comap m
  refine Submodule.span_le.mpr ?_ hf
  rintro _ ⟨b, l, t, r, hl, ht, hr, hn, hs, rfl⟩
  have hr' : ∀ y ∈ r ++ [x], y ∈ K := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hr y hy
    · simpa only [List.mem_singleton.mp hy] using hx
  have hn' : l.length + t.length + (r ++ [x]).length ≤ n + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  have h := radialWord_mem_filtration k L θ B A K b l t (r ++ [x]) hl ht hr' hn' hs
  change (fun a => (b.val a • radialWord k L θ l t r a) * gen x) ∈ F (n + 1) s
  simpa only [radialWord, Langlands.Archimedean.VermaPBW.word_append, word_cons, word_nil, mul_one, smul_mul_assoc,
    mul_assoc] using h

theorem constant_word_mem_radialWordFiltration {n s : ℕ} {t : List L}
    (ht : ∀ x ∈ t, x ∈ A) (hn : t.length ≤ n) (hs : t.length ≤ s) :
    constant (word k L t) ∈ F n s := by
  have h := radialWord_mem_filtration k L θ B A K (1 : B) [] t []
    (by simp) ht (by simp) (by simpa using hn) hs
  have hOne (a : Ω) : θ a (1 : U) = 1 := (θ a).map_one
  change (fun _ : Ω => word k L t) ∈ F n s
  simpa only [radialWord, Subalgebra.coe_one, Pi.one_apply, word_nil, hOne, one_mul, mul_one,
    one_smul] using h

variable (N : Set L)

/-- A root generator is a combination of a conjugated compact generator and a
compact generator, with both coefficients in `B`. -/
def HasRadialGeneratorReduction : Prop :=
  ∀ x ∈ N, ∃ y ∈ K, ∃ c e : B,
    ∀ a, gen x = c.val a • θ a (gen y) + e.val a • gen y

theorem constant_root_mul_mem_radialWordFiltration
    (hN : HasRadialGeneratorReduction k L θ B K N) {d : ℕ}
    (hd : degreeFiltration k L d ≤ (F d d).comap constant)
    {x : L} (hx : x ∈ N) {Y : U} (hY : Y ∈ degreeFiltration k L d) :
    constant (gen x * Y) ∈ F (d + 1) d := by
  obtain ⟨y, hy, c, e, he⟩ := hN x hx
  have hleft := conj_gen_mul_mem_radialWordFiltration k L θ B A K hy (hd hY)
  have hright := mul_gen_mem_radialWordFiltration k L θ B A K hy (hd hY)
  have hcomm := commutator_degreeOne_mem k L (generator_mem_degreeOne k L y) hY
  have hcomm' := radialWordFiltration_mono k L θ B A K (Nat.le_succ d) le_rfl (hd hcomm)
  have h := (F (d + 1) d).add_mem
    ((F (d + 1) d).add_mem
      (smul_mem_radialWordFiltration k L θ B A K c hleft)
      (smul_mem_radialWordFiltration k L θ B A K e hright))
    (smul_mem_radialWordFiltration k L θ B A K e hcomm')
  convert h using 1
  funext a
  change gen x * Y = c.val a • (θ a (gen y) * Y) + e.val a • (Y * gen y) +
    e.val a • (gen y * Y - Y * gen y)
  rw [he a, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub]
  abel

/-- If the root, split and compact directions span the Lie algebra, reducing root
generators gives a radial expression for every piece of the enveloping filtration. -/
theorem degreeFiltration_le_comap_radialWordFiltration
    (hS : Submodule.span k (N ∪ A ∪ K) = ⊤)
    (hN : HasRadialGeneratorReduction k L θ B K N) (d : ℕ) :
    degreeFiltration k L d ≤ (F d d).comap constant := by
  induction d with
  | zero =>
    rw [degreeFiltration_zero, Submodule.one_le]
    exact constant_word_mem_radialWordFiltration k L θ B A K
      (t := []) (by simp) (by simp) (by simp)
  | succ d ih =>
    refine (degreeFiltration_succ_le_boundedWords_sup_products k L N A K hS d).trans ?_
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact ih.trans (Submodule.comap_mono (radialWordFiltration_mono k L θ B A K
        (Nat.le_succ d) (Nat.le_succ d)))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, hld, rfl⟩
      exact constant_word_mem_radialWordFiltration k L θ B A K hl hld hld
    · rw [← Submodule.span_eq (degreeFiltration k L d), Submodule.span_mul_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, Y, hY, rfl⟩
      exact radialWordFiltration_mono k L θ B A K le_rfl (Nat.le_succ d)
        (constant_root_mul_mem_radialWordFiltration k L θ B A K N hN ih hx hY)
    · rw [← Submodule.span_eq (degreeFiltration k L d), Submodule.span_mul_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Y, hY, _, ⟨x, hx, rfl⟩, rfl⟩
      exact radialWordFiltration_mono k L θ B A K le_rfl (Nat.le_succ d)
        (mul_gen_mem_radialWordFiltration k L θ B A K hx (ih hY))

end Langlands.Algebra.UniversalEnveloping
