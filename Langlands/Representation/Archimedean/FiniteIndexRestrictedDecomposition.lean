import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # The internal decomposition of a finite-index restriction -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Archimedean

variable {G E F : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (H : Subgroup G) [H.Normal] (π : H →* (E →L[ℂ] E))

/-- An internal finite orthogonal sum of closed invariant subspaces, each
unitarily equivalent to a conjugate of the inducing action. -/
def IsFiniteOrthogonalConjugateDecomposition (ρ : H →* (F →L[ℂ] F)) : Prop :=
  ∃ (n : ℕ) (V : Fin n → Submodule ℂ F),
    (∀ i, IsClosed (V i : Set F)) ∧
    OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) ∧
    (⨆ i, V i) = ⊤ ∧
    ∃ (hV : ∀ i h (x : V i), ρ h x ∈ V i),
      ∀ i, ∃ (q : G ⧸ H) (e : V i ≃ₗᵢ[ℂ] E),
        ∀ h (x : V i), e ⟨ρ h x, hV i h x⟩ = π (MulAut.conjNormal q.out h) (e x)

variable [CompleteSpace E] [Fintype (G ⧸ H)]

local notation "P" => PiLp 2 (fun _ : G ⧸ H => E)
local notation "σ" => finiteIndexInducedAction H π

/-- An action realized as a closed subspace of the restricted induction has an
internal finite orthogonal decomposition into conjugates of the inducing action. -/
theorem isFiniteOrthogonalConjugateDecomposition_of_inducedEmbedding
    (hunit : ∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (ρ : H →* (F →L[ℂ] F)) (L : F →ₗᵢ[ℂ] P)
    (hClosed : IsClosed (L.toLinearMap.range : Set P))
    (hL : ∀ h x, L (ρ h x) = σ (h : G) (L x)) :
    IsFiniteOrthogonalConjugateDecomposition H π ρ := by
  classical
  let M := L.toLinearMap.range
  have hM : ∀ (h : H) x, x ∈ M → σ (h : G) x ∈ M := by
    rintro h _ ⟨x, rfl⟩
    exact ⟨ρ h x, hL h x⟩
  obtain ⟨s, hs, hortho, hsup⟩ :=
    exists_finiteOrthogonalIrreducibleDecomposition_restrict_finiteIndexInducedAction H π hunit
      hirr M hClosed hM
  let j := (Fintype.equivFin (↑s : Type _)).symm
  let V (i : Fin (Fintype.card (↑s : Type _))) : Submodule ℂ P := (j i).val
  let W (i : Fin (Fintype.card (↑s : Type _))) := (V i).comap L.toLinearMap
  have hVM (i) : V i ≤ M := hsup ▸ Finset.le_sup (f := id) (j i).property
  have hVClosed (i) : IsClosed (V i : Set P) := (hs (j i).val (j i).property).1
  have hSpan : (⨆ i, W i) = ⊤ := by
    apply Submodule.map_injective_of_injective L.injective
    rw [Submodule.map_iSup, ← LinearMap.range_eq_map]
    simp_rw [W, Submodule.map_comap_eq_self (hVM _)]
    change (⨆ i, V i) = M
    rw [← hsup, Finset.sup_eq_iSup]
    calc
      (⨆ i, V i) = ⨆ b : (↑s : Type _), b.val := j.iSup_congr (fun _ => rfl)
      _ = _ := iSup_subtype'' (↑s : Set (Submodule ℂ P)) id
  have hOrthogonal : OrthogonalFamily ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i k hik
    have hne : (j i).val ≠ (j k).val := fun he => hik (j.injective (Subtype.ext he))
    exact (hortho (j i).property (j k).property hne).comap L
  refine ⟨_, W, fun i => (hVClosed i).preimage L.continuous, hOrthogonal, hSpan, ?_⟩
  choose hV hIrr using fun i => (hs (j i).val (j i).property).2
  have hW (i) (h : H) (x : W i) : ρ h x ∈ W i := by
    change L (ρ h x) ∈ V i
    rw [hL]
    exact hV i h ⟨L x, x.property⟩
  refine ⟨hW, fun i => ?_⟩
  let : CompleteSpace (V i) := (hVClosed i).completeSpace_coe
  obtain ⟨q, e, he⟩ :=
    exists_linearIsometryEquiv_of_irreducible_restrict_finiteIndexInducedAction H π hunit hirr
      (V i) (hV i) (hIrr i)
  let B : W i →ₗᵢ[ℂ] V i :=
    { toLinearMap := (L.toLinearMap.comp (W i).subtype).codRestrict (V i) fun x => x.property
      norm_map' := fun x => L.norm_map x }
  have hB : Function.Surjective B := by
    intro y
    obtain ⟨x, hx⟩ := hVM i y.property
    have hxV : L x ∈ V i := hx.symm ▸ y.property
    exact ⟨⟨x, hxV⟩, Subtype.ext hx⟩
  refine ⟨q, (LinearIsometryEquiv.ofSurjective B hB).trans e, fun h x => ?_⟩
  change e (B ⟨ρ h x, hW i h x⟩) = π (MulAut.conjNormal q.out h) (e (B x))
  rw [← he h (B x)]
  exact congrArg e (Subtype.ext (hL h x))

end Langlands.Archimedean
