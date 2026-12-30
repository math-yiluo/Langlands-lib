import Langlands.Stabilization.Local.WeightedReal.CentralizerDescent
import Langlands.Stabilization.Local.Weighted.ScaledRhoDescentProof
import Langlands.LinearAlgebra.GMFamilyInducedValues

/-! # Descent through the split space of the induced centralizer -/

set_option autoImplicit false

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A L : Submodule ℝ E} {T U : Finset E} {ρ σ : E → E} {τ : A → A}

private lemma first_nonzero (hle : L ≤ A) {x : E} (hx : restrictedRoot L x ≠ 0) :
    restrictedRoot A x ≠ 0 := by
  intro h
  apply hx
  rw [← restrictedRoot_nested hle x, h, Submodule.coe_zero]
  exact map_zero L.orthogonalProjectionOnto

private lemma through_roots (hle : L ≤ A) (T : Finset E) :
    (restrictedRoots L (rootsThrough A T)).erase 0 = (restrictedRoots L T).erase 0 := by
  ext β
  simp only [Finset.mem_erase]
  refine and_congr_right fun hβ => ⟨?_, ?_⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hδ).2
    exact Finset.mem_image.mpr ⟨y, hy, (restrictedRoot_nested hle y).symm⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    have hδ : restrictedRoot A x ∈ (restrictedRoots A T).erase 0 :=
      Finset.mem_erase.mpr ⟨first_nonzero hle hβ, Finset.mem_image_of_mem _ hx⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem A.subtype hδ,
      restrictedRoot_nested hle x⟩

/-- Project the induced vector at a single intermediate root, retaining its entire fibre. -/
private lemma through_vector (hle : L ≤ A)
    (hτ : ∀ δ ∈ (restrictedRoots A T).erase 0, τ δ = projectedRho A T ρ δ)
    (δ : A) (hδ : δ ∈ (restrictedRoots A T).erase 0) :
    restrictedRoot L (vectorThrough A τ (A.subtype δ)) =
      ∑ x ∈ T with restrictedRoot A x = δ, restrictedRoot L (ρ x) := by
  have he : restrictedRoot A (A.subtype δ) = δ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self δ
  rw [vectorThrough, he, hτ δ hδ, projectedRho]
  let f := L.orthogonalProjectionOnto.comp A.subtypeL
  change f (∑ x ∈ T with restrictedRoot A x = δ, restrictedRoot A (ρ x)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => restrictedRoot_nested hle (ρ x)

/-- For nonzero `β`, the intermediate zero root cannot contribute to the double sum. -/
private lemma through_fibre (hle : L ≤ A)
    (hτ : ∀ δ ∈ (restrictedRoots A T).erase 0, τ δ = projectedRho A T ρ δ)
    (β : L) (hβ : β ≠ 0) :
    projectedRho L (rootsThrough A T) (vectorThrough A τ) β = projectedRho L T ρ β := by
  unfold projectedRho rootsThrough
  rw [Finset.filter_image, Finset.sum_image (Set.injOn_of_injective A.subtype_injective)]
  let s := ((restrictedRoots A T).erase 0).filter fun δ => restrictedRoot L (A.subtype δ) = β
  trans ∑ δ ∈ s, ∑ x ∈ T with restrictedRoot A x = δ, restrictedRoot L (ρ x)
  · exact Finset.sum_congr rfl fun δ hδ => through_vector hle hτ δ (Finset.mem_filter.mp hδ).1
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro x hx
  rw [show restrictedRoot A x ∈ s ↔ restrictedRoot A x ∈ (restrictedRoots A T).erase 0 ∧
        restrictedRoot L (restrictedRoot A x : E) = β from Finset.mem_filter, restrictedRoot_nested hle]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact Finset.mem_erase.mpr ⟨first_nonzero hle (by rw [h]; exact hβ),
    Finset.mem_image_of_mem _ hx⟩

/-- The chamber test depends only on the nonzero restriction to `L`. -/
private lemma positive_restrictions (L : Submodule ℝ E) (T S : Finset E) (β : L) :
    β ∈ restrictedRoots L (centralizerPositive L T S) ↔
      β ∈ (restrictedRoots L T).erase 0 ∧
        ∃ α ∈ restrictedRoots L S, ∃ q : ℚ, 0 < q ∧ β = (q : ℝ) • α := by
  constructor
  · intro hb
    obtain ⟨δ, hd, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hδ, hn, hp⟩ := Finset.mem_filter.mp hd
    exact ⟨Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ hδ⟩, hp⟩
  · rintro ⟨hb, hp⟩
    obtain ⟨hn, hx⟩ := Finset.mem_erase.mp hb
    obtain ⟨δ, hd, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨δ, Finset.mem_filter.mpr ⟨hd, hn, hp⟩, rfl⟩

private lemma same_product (hr : (restrictedRoots L U).erase 0 = (restrictedRoots L T).erase 0)
    (hv : ∀ β : L, β ≠ 0 → projectedRho L U σ β = projectedRho L T ρ β) (b : L → ℝ) :
    centralizerProduct L U σ b = centralizerProduct L T ρ b := by
  funext S Λ
  have hs : restrictedRoots L (centralizerPositive L U S) =
      restrictedRoots L (centralizerPositive L T S) := by
    ext β
    rw [positive_restrictions, positive_restrictions, hr]
  unfold centralizerProduct correctionFamily
  refine Finset.prod_congr hs fun β hb => ?_
  have hn := (Finset.mem_erase.mp ((positive_restrictions L T S β).mp hb).1).1
  rw [rootCorrection, rootCorrection, hv β hn]

/-- Inducing the coefficients at `A` preserves the chamber product and the real
Levi value at each projected height, as in MW V.6.2(3). -/
theorem centralizerDescent (A : Submodule ℝ E) (T : Finset E) (ρ : E → E) (τ : A → A) :
    CentralizerDescentStatement A T ρ τ := by
  intro h
  have hτ := ((scaledRhoDescent A T ρ).2 τ h).2
  refine ⟨hτ, ?_⟩
  intro L hle U σ
  have hr := through_roots hle T
  have hv := through_fibre hle hτ
  have hc := same_product hr hv
  refine ⟨hr, hv, hc, ?_⟩
  intro R a K
  funext H
  unfold centralizerLeviValue U σ
  rw [hc]

end Langlands.Stabilization.Local.WeightedReal.LogGerms
