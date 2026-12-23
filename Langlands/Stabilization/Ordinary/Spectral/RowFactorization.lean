import Langlands.Stabilization.Ordinary.Spectral.RowComponents

/-! # Local expansion from orbital factorization and component covers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Stabilization.Ordinary.Spectral

open Function

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}
  {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {R : Δ → T →ₗ[ℂ] ℂ}
  {v : V} {K : Submodule ℂ (H v)} {par : Set (Submodule ℂ (H v))}
  {e : H v →ₗ[ℂ] H v} {X C N : Submodule ℂ (H v)} {σ : Set (H v →ₗ[ℂ] ℂ)}

/-- On a piece `X`, each nonzero orbital row factors into a local evaluation
and a factor away from `v`. All local evaluations from `σ` can be paired with
this same remaining factor in the span of the global rows. -/
def FactorsOn (p : MultilinearMap ℂ H T) (R : Δ → T →ₗ[ℂ] ℂ) (v : V)
    (e : H v →ₗ[ℂ] H v) (X : Submodule ℂ (H v)) (σ : Set (H v →ₗ[ℂ] ℂ)) : Prop :=
  ∀ δ, (∀ y ∈ X, ∀ f, R δ (p (update f v y)) = 0) ∨
    ∃ τ ∈ σ, ∃ a : (∀ v, H v) → ℂ,
      (∀ y ∈ X, ∀ f, R δ (p (update f v y)) = τ y * a f) ∧
      ∀ φ ∈ σ, ∃ L ∈ Submodule.span ℂ (Set.range R),
        ∀ f, φ (e (f v)) * a f = L (p f)

/-- Conditions at one height. The two subspaces of `X` represent the
cuspidal condition and the kernel of the local orbital evaluations. -/
structure OrbitalPiece (p : MultilinearMap ℂ H T) (P : (∀ v, H v) → Prop)
    (R : Δ → T →ₗ[ℂ] ℂ) (v : V) (K : Submodule ℂ (H v))
    (par : Set (Submodule ℂ (H v))) (e : H v →ₗ[ℂ] H v)
    (X C N : Submodule ℂ (H v)) (σ : Set (H v →ₗ[ℂ] ℂ)) : Prop where
  image : ∀ x, e x ∈ X
  cusp : C ≤ X
  null : N ≤ X
  retain : ∀ f, P f → ∀ y ∈ X, (e (f v) ∈ C → y ∈ C) → P (update f v y)
  factor : FactorsOn p R v e X σ
  kernel : ∀ x ∈ X, x ∈ N ↔ ∀ φ ∈ σ, φ x = 0
  detect : ∀ x ∈ X, (∀ φ ∈ σ, C ≤ LinearMap.ker φ → φ x = 0) → x ∈ C ⊔ N
  cover : ComponentCover K X par
  coverC : ComponentCover K C par
  coverN : ComponentCover K N par
  coverCN : ComponentCover K (C ⊓ N) par

namespace OrbitalPiece

variable (h : OrbitalPiece p P R v K par e X C N σ)
include h

private theorem preserves {A : Submodule ℂ (H v)} (ha : A ≤ X) (φ : H v →ₗ[ℂ] ℂ)
    (hφ : φ ∈ σ ∨ A ≤ N) : PreservesRows p R v (φ.comp e) A := by
  intro y hy δ
  rcases h.factor δ with hz | ⟨τ, hτ, a, he, hmul⟩
  · exact ⟨0, Submodule.zero_mem _, fun f => by rw [hz y (ha hy), mul_zero]; rfl⟩
  rcases hφ with hφ | hn
  · obtain ⟨L, hL, hl⟩ := hmul φ hφ
    refine ⟨τ y • L, Submodule.smul_mem _ _ hL, fun f => ?_⟩
    rw [he y (ha hy), LinearMap.comp_apply, mul_left_comm, hl]
    rfl
  · have hz := (h.kernel y (ha hy)).mp (hn hy) τ hτ
    exact ⟨0, Submodule.zero_mem _, fun f => by rw [he y (ha hy), hz, zero_mul, mul_zero]; rfl⟩

private theorem test {L : H v →ₗ[ℂ] H v}
    (hl : ∀ d ∈ replacementPairs p P R v K par, d.1 (L d.2) = 0)
    {J : Submodule ℂ (H v)} (hj : J ≤ X) (hc : ComponentCover K J par)
    (φ : H v →ₗ[ℂ] ℂ) (hn : φ ∈ σ ∨ J ≤ N) (hk : C ≤ LinearMap.ker φ ∨ J ≤ C) :
    ∀ x ∈ J, φ (e (L x)) = 0 := by
  have hb (A : Submodule ℂ (H v)) (ha : A ≤ J) (hap : A ≤ K ∨ A ∈ par) :
      A ≤ LinearMap.ker ((φ.comp e).comp L) := by
    intro y hy
    refine hl (φ.comp e, y) ⟨A, hy, hap, h.preserves (ha.trans hj) φ
      (hn.imp_right (ha.trans ·)), ?_⟩
    intro f hf hne z hz
    refine h.retain f hf z (hj (ha hz)) fun hmem => ?_
    rcases hk with hk | hk
    · exact (hne (hk hmem)).elim
    · exact hk (ha hz)
  have hJ : J ≤ LinearMap.ker ((φ.comp e).comp L) := le_trans hc
    (sup_le (hb _ inf_le_left (Or.inl inf_le_right))
      (iSup_le fun A => iSup_le fun hA => iSup_le fun ha => hb A ha (Or.inr hA)))
  exact fun _ hx => hJ hx

/-- Component covers lift the vanishing on replacement pairs to four
mapping properties of the composite with the piece operator. -/
theorem crosses : Interpolation.Crosses (replacementPairs p P R v K par) e X C N := by
  refine ⟨h.cusp, h.null, h.image, fun L hl => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact h.detect _ (h.image _) fun φ hφ hk =>
      h.test hl le_rfl h.cover φ (Or.inl hφ) (Or.inl hk) x hx
  · intro x hx
    exact (h.kernel _ (h.image _)).mpr fun φ hφ =>
      h.test hl h.cusp h.coverC φ (Or.inl hφ) (Or.inr le_rfl) x hx
  · intro x hx
    by_contra hn
    obtain ⟨φ, hne, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hk : C ≤ LinearMap.ker φ := by
      intro y hy
      change φ y ∈ (⊥ : Submodule ℂ ℂ)
      rw [← hz]
      exact ⟨y, hy, rfl⟩
    exact hne (h.test hl h.null h.coverN φ (Or.inr le_rfl) (Or.inl hk) x hx)
  · intro x hx
    by_contra hn
    obtain ⟨φ, hne⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    exact hne (h.test hl (inf_le_left.trans h.cusp) h.coverCN φ
      (Or.inr inf_le_right) (Or.inr inf_le_left) x hx)

end OrbitalPiece

/-- Assemble the local expansion from the orbital data on individual pieces. -/
theorem localExpansion_of_pieces {B : Type*} (e : B → H v →ₗ[ℂ] H v)
    {X C N : B → Submodule ℂ (H v)} {σ : B → Set (H v →ₗ[ℂ] ℂ)}
    (h : ∀ b, OrbitalPiece p P R v K par (e b) (X b) (C b) (N b) (σ b))
    (hsum : ∀ s : Finset (H v), (∀ x ∈ s, ∃ f, P f ∧ f v = x) →
      ∃ t : Finset B, ∀ x ∈ s, ∑ b ∈ t, e b x = x) :
    LocalExpansion p P R v K par :=
  localExpansion_of_crosses e (fun b => (h b).crosses) hsum

end Langlands.Stabilization.Ordinary.Spectral
