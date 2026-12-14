import Langlands.TraceFormula.SeparatedFactoredTraceComparison
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Character separation with limiting multiplicities -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter TraceFormula
open scoped Topology

/-- Expand a complex sum with natural multiplicities by actually repeating the indices. -/
theorem kpTrace_hasSum_copies {J : Type*} (m : J → ℕ) (b : J → ℂ) {a : ℂ}
    (h : HasSum (fun j => (m j : ℂ) * b j) a) :
    HasSum (fun j : Σ j, Fin (m j) => b j.1) a := by
  refine h.sigma_of_hasSum (fun j => ?_) ?_
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (hasSum_fintype (fun _ : Fin (m j) => b j))
  · apply Summable.of_norm
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast] using h.summable.norm

variable {I J V : Type*} {H : V → Type*} [∀ v, Semiring (H v)] [∀ v, Algebra ℂ (H v)]
  (χ : I ⊕ J → (v : V) → H v →ₐ[ℂ] ℂ) (i₀ : I)

/-- The covering indices with all the prescribed Hecke eigencharacters. -/
abbrev kpTraceFiber := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))

/-- Hecke moment identities for a net of auxiliary tests, with convergence required
only on the two selected fibres. The right coefficients already include any common
normalizing factor in the moment identity. -/
def kpTraceHeckeLimit (a : ℂ) (b : kpTraceFiber χ i₀ → ℂ) : Prop :=
  ∃ (T : Type) (l : Filter T) (_ : l.NeBot) (A : T → I → ℂ) (B : T → J → ℂ),
    (∀ (t : T) (S : Finset V) (h : ∀ v, H v), ∃ z : ℂ,
      HasSum (fun i => A t i * ∏ v ∈ S, χ (.inl i) v (h v)) z ∧
      HasSum (fun j => B t j * ∏ v ∈ S, χ (.inr j) v (h v)) z) ∧
    Tendsto (fun t => A t i₀) l (𝓝 a) ∧
    (∀ j : kpTraceFiber χ i₀, Tendsto (fun t => B t j.val) l (𝓝 (b j))) ∧
    ∃ d : kpTraceFiber χ i₀ → ℝ, Summable d ∧
      ∀ᶠ t in l, ∀ j : kpTraceFiber χ i₀, ‖B t j.val‖ ≤ d j

variable {χ i₀}

/-- Separate before taking the limit, so no majorant on the rest of the spectrum is needed. -/
theorem kpTraceHeckeLimit.hasSum {a : ℂ} {b : kpTraceFiber χ i₀ → ℂ}
    (h : kpTraceHeckeLimit χ i₀ a b)
    (hb : ∀ v (x : H v), ∃ C : ℝ, ∀ i, ‖χ i v x‖ ≤ C)
    (hc : ∀ v (x : H v), ∃ y : H v, ∀ i, χ i v y = starRingEnd ℂ (χ i v x))
    (hi : ∀ i, (∀ v, χ (.inl i) v = χ (.inl i₀) v) → i = i₀) : HasSum b a := by
  obtain ⟨T, l, hl, A, B, he, ha, ht, d, hd, hdom⟩ := h
  have hsep (t : T) : (∑' j : kpTraceFiber χ i₀, B t j.val) = A t i₀ := by
    have hcomp (S : Finset V) (x : ∀ v, H v) := he t S x
    have hs := boundedCharacterTraceComparison I J V H χ (A t) (B t) 1 hb hc (by
      intro S x
      obtain ⟨z, hz, hz'⟩ := hcomp S x
      exact ⟨z, z, hz, hz', (one_mul _).symm⟩) i₀
    rw [one_mul] at hs
    rw [← hs, tsum_eq_single (⟨i₀, fun _ => rfl⟩ : HeckeCharacterFiber
      (fun i => χ (.inl i)) (χ (.inl i₀)))]
    intro i hne
    exact (hne (Subtype.ext (hi i.val i.property))).elim
  have hsum : Summable b := hd.of_norm_bounded fun j =>
    le_of_tendsto (ht j).norm (hdom.mono fun _ hh => hh j)
  have heq := tendsto_tsum_of_dominated_convergence
    (f := fun t (j : kpTraceFiber χ i₀) => B t j.val) hd ht hdom
  rw [funext hsep] at heq
  exact (tendsto_nhds_unique heq ha) ▸ hsum.hasSum

/-- With one common nonzero factor, the limiting coefficients give an unweighted
summable family indexed by the copies of the matching representations. -/
theorem kpTraceHeckeLimit.copies {a C : ℂ} {b : kpTraceFiber χ i₀ → ℂ}
    (m : kpTraceFiber χ i₀ → ℕ)
    (h : kpTraceHeckeLimit χ i₀ a (fun j => (m j : ℂ) * (C * b j))) (hC : C ≠ 0)
    (hb : ∀ v (x : H v), ∃ D : ℝ, ∀ i, ‖χ i v x‖ ≤ D)
    (hc : ∀ v (x : H v), ∃ y : H v, ∀ i, χ i v y = starRingEnd ℂ (χ i v x))
    (hi : ∀ i, (∀ v, χ (.inl i) v = χ (.inl i₀) v) → i = i₀) :
    Summable (fun j : Σ j, Fin (m j) => b j.1) ∧
      a = C * ∑' j : Σ j, Fin (m j), b j.1 := by
  have hs := kpTrace_hasSum_copies m (fun j => C * b j) (h.hasSum hb hc hi)
  have h' : HasSum (fun j : Σ j, Fin (m j) => b j.1) (C⁻¹ * a) := by
    simpa only [inv_mul_cancel_left₀ hC] using hs.mul_left C⁻¹
  exact ⟨h'.summable, by rw [h'.tsum_eq, mul_inv_cancel_left₀ hC]⟩

end Langlands.KazhdanPatterson
