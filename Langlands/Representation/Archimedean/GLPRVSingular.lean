import Langlands.Representation.Archimedean.GLPRVLowestCore
import Langlands.Representation.Archimedean.BGChaseCore

/-!
# The quotient of a lower Verma module by its `𝔰𝔩_2`-singular vectors

For `ξ` with `ξ_{i+1} - ξ_i = k_i ∈ ℕ`, the vectors `s_i = E_{i,i+1}^{k_i+1} gen` of the lower Verma
module `M⁻(ξ)` are killed by the strictly lower triangular matrix units. The quotient `Q(ξ)` of
`M⁻(ξ)` by the submodule they generate satisfies the hypotheses `IsLowestCyclic`, and every
element of that submodule is a sum `∑ y_i s_i` with `y_i ∈ U(𝔫⁺)`.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open Langlands.Archimedean.VermaPBW Langlands.Algebra.UniversalEnveloping Kostant

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

section LowestVector

variable {X : Type*} [AddCommGroup X] [Module (VermaGL.glU n) X] [Module ℂ X]
  [IsScalarTower ℂ (VermaGL.glU n) X]

theorem lowest_W_lo_smul (μ : Fin n → ℂ) (x : X) (hlow : ∀ p q : Fin n, q < p → eU p q • x = 0)
    (hdiag : ∀ p, eU p p • x = μ p • x) (l : List (Idx n)) (hl : ∀ c ∈ l, ¬ c.1 < c.2) :
    W n l • x = (l.map (vVal n μ 0)).prod • x := by
  induction l with
  | nil => simp [W_nil]
  | cons c l ih =>
    rw [W_cons, mul_smul, ih fun d hd => hl d (List.mem_cons_of_mem c hd), smul_comm]
    have hc := hl c List.mem_cons_self
    have : UniversalEnvelopingAlgebra.ι ℂ (unitE n c) • x = vVal n μ 0 c • x := by
      change eU c.1 c.2 • x = _
      rcases lt_or_eq_of_le (not_lt.mp hc) with h | h
      · rw [hlow c.1 c.2 h, vVal, ite_eq_right hc, ite_eq_right (ne_of_gt h), zero_smul]
      · have h' : c.1 = c.2 := h.symm
        obtain ⟨p, q⟩ := c
        dsimp only at h'
        subst h'
        rw [hdiag, vVal, ite_eq_right hc, ite_eq_left rfl]
    rw [this, smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem lowest_basisU_smul (μ : Fin n → ℂ) (x : X) (hlow : ∀ p q : Fin n, q < p → eU p q • x = 0)
    (hdiag : ∀ p, eU p p • x = μ p • x) (α : Idx n →₀ ℕ) :
    basisU n α • x = chiLo n μ (monoLo n (loPart n α)) • (incUp n (monoUp n (upPart n α)) • x) := by
  rw [basisU_eq_subInc, mul_smul]
  change incUp n (monoUp n (upPart n α)) • (incLo n (monoLo n (loPart n α)) • x) = _
  have h : incLo n (monoLo n (loPart n α)) • x = chiLo n μ (monoLo n (loPart n α)) • x := by
    rw [subInc_monoLo, lowest_W_lo_smul μ x hlow hdiag]
    · congr 1
      rw [chiLo, monoLo, orderedMonomial, subChar_word, List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply]
      rw [muLo_subBasis n 0]
    · intro c hc
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
      exact c'.2
  rw [h, smul_comm]

/-- The `U(𝔤)`-span of a lowest weight vector is its `U(𝔫⁺)`-span. -/
theorem lowest_smul_mem_span (μ : Fin n → ℂ) (x : X) (hlow : ∀ p q : Fin n, q < p → eU p q • x = 0)
    (hdiag : ∀ p, eU p p • x = μ p • x) (u : VermaGL.glU n) :
    u • x ∈ Submodule.span ℂ (Set.range fun β : UpIdx n →₀ ℕ => incUp n (monoUp n β) • x) := by
  have hu : u ∈ Submodule.span ℂ (Set.range (basisU n)) := by
    rw [(basisU n).span_eq]; trivial
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, rfl⟩ := hy
    rw [lowest_basisU_smul μ x hlow hdiag]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_smul]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [smul_assoc]; exact Submodule.smul_mem _ c hy

end LowestVector

/-! ## Singular vectors of lower Verma modules -/

variable (ξ : Fin n → ℂ) (k : Fin n → ℕ)

theorem verma_lower (p q : Fin n) (h : q < p) : eU p q • VermaGL.gen n ξ = 0 :=
  BGChase.unitU_smul_gen_of_lt ξ h

theorem verma_diag (p : Fin n) : eU p p • VermaGL.gen n ξ = ξ p • VermaGL.gen n ξ :=
  BGChase.unitU_smul_gen_diag ξ p

/-- The lower root vectors other than `E_{j,i}` kill `E_{i,j}^m gen` (`j = i + 1`). -/
theorem lower_smul_pow_gen {i j : Fin n} (hij : (j : ℕ) = i + 1) (m : ℕ) :
    ∀ p q : Fin n, q < p → ¬ (p = j ∧ q = i) → eU p q • (eU i j ^ m • VermaGL.gen n ξ) = 0 := by
  induction m with
  | zero => intro p q h _; rw [pow_zero, one_smul]; exact verma_lower ξ p q h
  | succ m ih =>
    intro p q hqp hpq
    have hc := eU_comm p q i j
    have h' : eU p q * eU i j = eU i j * eU p q +
        ((if q = i then eU p j else 0) - (if j = p then eU i q else 0)) := by
      rw [← hc]; abel
    rw [pow_succ', mul_smul, ← mul_smul, h', add_smul, mul_smul, ih p q hqp hpq, smul_zero,
      zero_add, sub_smul]
    have hi : (i : ℕ) < j := by omega
    have t1 : (if q = i then eU p j else 0) • (eU i j ^ m • VermaGL.gen n ξ) = 0 := by
      split_ifs with hq
      · subst hq
        have hpj : p ≠ j := fun h => hpq ⟨h, rfl⟩
        have hjp : j < p := by
          rw [Fin.lt_def]; have : (q : ℕ) < p := hqp
          rcases Nat.lt_or_ge (j : ℕ) p with h | h
          · exact h
          · exfalso; apply hpj; exact Fin.ext (by omega)
        exact ih p j hjp (fun h => by rw [Fin.lt_def] at hjp; omega)
      · exact zero_smul _ _
    have t2 : (if j = p then eU i q else 0) • (eU i j ^ m • VermaGL.gen n ξ) = 0 := by
      split_ifs with hp
      · subst hp
        have hqi : q ≠ i := fun h => hpq ⟨rfl, h⟩
        have hqi' : q < i := by
          rw [Fin.lt_def]; have : (q : ℕ) < j := hqp
          rcases Nat.lt_or_ge (q : ℕ) i with h | h
          · exact h
          · exfalso; apply hqi; exact Fin.ext (by omega)
        exact ih i q hqi' (fun h => by rw [Fin.lt_def] at hqi'; omega)
      · exact zero_smul _ _
    rw [t1, t2, sub_zero]

/-- `s_i = E_{i,j}^{k_i + 1} gen` is killed by the strictly lower triangular matrix units. -/
theorem lower_smul_singular (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → ξ j = ξ i + k i)
    {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    ∀ p q : Fin n, q < p → eU p q • (eU i j ^ (k i + 1) • VermaGL.gen n ξ) = 0 := by
  intro p q hqp
  by_cases hpq : p = j ∧ q = i
  · obtain ⟨rfl, rfl⟩ := hpq
    have hne : p ≠ q := ne_of_gt hqp
    have key := x_mul_y_pow_smul (eU p q) (eU q p) (eU p p - eU q q) (sl2_hxy hne) (sl2_hhy hne)
      (VermaGL.gen n ξ) (k q) (verma_lower ξ p q hqp)
      (by rw [sub_smul, verma_diag, verma_diag, ← sub_smul, hgap q p hij]; congr 1; ring) (k q)
    rw [key, sub_self, mul_zero, zero_smul]
  · exact lower_smul_pow_gen ξ hij (k i + 1) p q hqp hpq

/-- The submodule of `M⁻(ξ)` generated by the singular vectors `s_i`. -/
def singularSub : Submodule (VermaGL.glU n) (VermaGL.LowerVerma n ξ) :=
  Submodule.span (VermaGL.glU n)
    {s | ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ s = eU i j ^ (k i + 1) • VermaGL.gen n ξ}

/-- The quotient `Q(ξ) = M⁻(ξ) / Σ U s_i`. -/
abbrev VermaQuot := VermaGL.LowerVerma n ξ ⧸ singularSub ξ k

/-- The generator of `Q(ξ)`. -/
def qgen : VermaQuot ξ k := Submodule.Quotient.mk (VermaGL.gen n ξ)

theorem isLowestCyclic_qgen (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → ξ j = ξ i + k i) :
    IsLowestCyclic ξ k (qgen ξ k) where
  lower p q h := by
    rw [qgen, ← Submodule.Quotient.mk_smul, verma_lower ξ p q h, Submodule.Quotient.mk_zero]
  diag p := by
    rw [qgen, ← Submodule.Quotient.mk_smul, verma_diag, Submodule.Quotient.mk_smul]
  rel i j hij := by
    rw [qgen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, j, hij, rfl⟩
  gap := hgap
  cyclic m := by
    obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m'
    exact ⟨u, by rw [qgen, ← Submodule.Quotient.mk_smul, BGChase.smul_gen]⟩

/-- Every element of `Σ U s_i` is a sum `Σ y_i s_i` with `y_i ∈ U(𝔫⁺)`. -/
theorem mem_singularSub_iff (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → ξ j = ξ i + k i)
    {m : VermaGL.LowerVerma n ξ} (hm : m ∈ singularSub ξ k) :
    m ∈ Submodule.span ℂ {s | ∃ (i j : Fin n) (y : UniversalEnvelopingAlgebra ℂ (nUp n)),
      (j : ℕ) = i + 1 ∧ s = incUp n y • (eU i j ^ (k i + 1) • VermaGL.gen n ξ)} := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, j, 1, hij, by rw [map_one, one_smul]⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul u x hxS hx =>
    clear hxS
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, y, hij, rfl⟩ := hz
      rw [← mul_smul]
      set s := eU i j ^ (k i + 1) • VermaGL.gen n ξ
      have hlow := lower_smul_singular ξ k hgap hij
      have hwt := IsWt.pow_eU_smul (verma_diag ξ) i j (k i + 1)
      have hmem := lowest_smul_mem_span _ s hlow hwt (u * incUp n y)
      refine Submodule.span_le.mpr ?_ hmem
      rintro _ ⟨β, rfl⟩
      exact Submodule.subset_span ⟨i, j, monoUp n β, hij, rfl⟩
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha

end Langlands.Archimedean.GLPRV
