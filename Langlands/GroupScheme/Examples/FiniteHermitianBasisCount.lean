import Langlands.GroupScheme.Examples.FiniteHermitianOrthonormalBasis

/-! # Counting ordered orthonormal bases over finite fields -/

noncomputable section

open Module
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.GroupScheme.FiniteHermitian

open SU3Root

universe u v

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {V : Type v} [AddCommGroup V] [Module L V]
  (h : V →ₗ[L] V →ₛₗ[(fieldInvolution K L).bar.toRingHom] L)

/-- Ordered orthonormal families of a fixed length. -/
abbrev OrthonormalFamilies (n : ℕ) :=
  {b : Fin n → V // IsOrthonormal h b}

private abbrev orthogonalLine (x : V) : Submodule L V :=
  (L ∙ x).orthogonalBilin h.flip

private theorem mem_orthogonalLine {x y : V} :
    y ∈ orthogonalLine h x ↔ h y x = 0 := by
  change y ∈ (L ∙ x).orthogonalBilin h.flip ↔ _
  rw [Submodule.orthogonalBilin_span_singleton]
  rfl

private abbrev restrictedPairing (x : V) :=
  h.domRestrict₁₂ (orthogonalLine h x) (orthogonalLine h x)

private theorem separates_restrictedPairing
    (hn : ∀ x, (∀ y, h x y = 0) → x = 0) {x : V} (hx : h x x = 1) :
    ∀ a, (∀ b, restrictedPairing h x a b = 0) → a = 0 := by
  have hcompl := Sesquilinear.isCompl_span_orthogonal (B := h.flip) (x := x)
    (hx.trans_ne one_ne_zero)
  intro a ha
  apply Subtype.ext
  apply hn
  intro y
  have hy : y ∈ (L ∙ x) ⊔ orthogonalLine h x := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hax : h (a : V) x = 0 := (mem_orthogonalLine h).1 a.property
  have haw : h (a : V) w = 0 := ha ⟨w, hw⟩
  rw [map_add, map_smulₛₗ, hax, haw, smul_zero, zero_add]

private def orthonormalFamiliesSuccEquiv
    (hbar : ∀ x y, (fieldInvolution K L).bar (h x y) = h y x) (n : ℕ) :
    OrthonormalFamilies h (n + 1) ≃
      Σ x : {x : V // h x x = 1}, OrthonormalFamilies (restrictedPairing h x.val) n where
  toFun b :=
    ⟨⟨b.val 0, b.property.2 0⟩,
      ⟨fun i => ⟨b.val i.succ, (mem_orthogonalLine h).2 (b.property.1 (Fin.succ_ne_zero i))⟩,
        fun _ _ hij => b.property.1 (Fin.succ_injective _ |>.ne hij),
        fun i => b.property.2 i.succ⟩⟩
  invFun x := ⟨Fin.cons x.1.val (fun i => (x.2.val i : V)), by
    refine ⟨?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j <;> intro hij <;>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
      · exact (hij rfl).elim
      · rw [← hbar, (mem_orthogonalLine h).1 (x.2.val j).property, map_zero]
      · exact (mem_orthogonalLine h).1 (x.2.val i).property
      · exact x.2.property.1 (ne_of_apply_ne _ hij)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Fin.cons_zero] using x.1.property
      · rw [Fin.cons_succ]
        exact x.2.property.2 i⟩
  left_inv b := Subtype.ext (Fin.cons_self_tail b.val)
  right_inv := by
    rintro ⟨x, b⟩
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      exact Fin.cons_zero (α := fun _ : Fin (n + 1) => V) x.val (fun i => (b.val i : V))
    · apply heq_of_eq
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact Fin.cons_succ (α := fun _ : Fin (n + 1) => V) x.val (fun i => (b.val i : V)) i

/-- In a nondegenerate Hermitian space of dimension `n`, the number of ordered
orthonormal families of length `n` is the product of the norm-one vector counts
in dimensions `1` through `n`. -/
theorem card_orthonormalFamilies [Finite L] [FiniteDimensional L V]
    (hbar : ∀ x y, (fieldInvolution K L).bar (h x y) = h y x)
    (hn : ∀ x, (∀ y, h x y = 0) → x = 0) (n : ℕ) (hd : finrank L V = n) :
    Nat.card (OrthonormalFamilies h n) = ∏ i : Fin n, Nat.card (NormOneVectors K L (i.val + 1)) := by
  classical
  induction n generalizing V with
  | zero =>
    have : Unique (OrthonormalFamilies h 0) :=
      ⟨⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩,
        fun b => Subtype.ext (funext fun i => i.elim0)⟩
    simp
  | succ n ih =>
    have : Finite V := Module.finite_of_finite L
    let : Fintype {x : V // h x x = 1} := Fintype.ofFinite _
    have hcard : Nat.card {x : V // h x x = 1} = Nat.card (NormOneVectors K L (n + 1)) := by
      obtain ⟨b, hb⟩ := exists_orthonormalBasis h hbar hn
      simpa only [hd] using Nat.card_congr (normOneEquiv h b hb)
    rw [Nat.card_congr (orthonormalFamiliesSuccEquiv h hbar n), Nat.card_sigma]
    have htail (x : {x : V // h x x = 1}) :
        Nat.card (OrthonormalFamilies (restrictedPairing h x.val) n) =
          ∏ i : Fin n, Nat.card (NormOneVectors K L (i.val + 1)) := by
      have hx₀ : (x : V) ≠ 0 := fun hx => by
        have hxx := x.property
        rw [hx, map_zero] at hxx
        exact zero_ne_one hxx
      have hcompl := Sesquilinear.isCompl_span_orthogonal (B := h.flip) (x := x.val)
        (x.property.trans_ne one_ne_zero)
      have hrank := Submodule.finrank_add_eq_of_isCompl hcompl.symm
      rw [finrank_span_singleton hx₀, hd] at hrank
      exact ih (restrictedPairing h x.val) (fun a b => hbar a b)
        (separates_restrictedPairing h hn x.property) (Nat.succ.inj hrank)
    simp only [htail, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    exact mul_comm _ _

end Langlands.GroupScheme.FiniteHermitian
