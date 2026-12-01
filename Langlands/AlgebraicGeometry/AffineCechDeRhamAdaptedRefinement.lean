import Langlands.AlgebraicGeometry.AffineCechDeRhamTrivializingRefinement

/-! # Finite affine refinements adapted to a morphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {X : Scheme.{u}}

/-- On a quasi-compact scheme, there is a finite affine cover with nonempty
charts, each contained in a chart of a given affine cover and mapped into a
chart of a given affine cover of a target. -/
theorem exists_adaptedRefinement [CompactSpace X] (W : Scheme.AffineOpenCover.{u} X)
    {Y : Scheme.{u}} (b : X ⟶ Y) (V : Scheme.AffineOpenCover.{u} Y) :
    ∃ (U' : Scheme.AffineOpenCover.{u} X) (β : U'.I₀ → W.I₀) (δ : U'.I₀ → V.I₀),
      Finite U'.I₀ ∧ (∀ i, coverOpens U' i ≤ coverOpens W (β i)) ∧
      (∀ i, coverOpens U' i ≤ b ⁻¹ᵁ coverOpens V (δ i)) ∧ ∀ i, ∃ x, x ∈ coverOpens U' i := by
  classical
  have hO : ∀ x : X, ∃ A : X.Opens, IsAffineOpen A ∧ x ∈ A ∧ A ≤ coverOpens W (W.idx x) ∧
      A ≤ b ⁻¹ᵁ coverOpens V (V.idx (b x)) := by
    intro x
    let O : X.Opens := coverOpens W (W.idx x) ⊓ b ⁻¹ᵁ coverOpens V (V.idx (b x))
    have hxO : x ∈ O := ⟨W.covers x, V.covers (b x)⟩
    obtain ⟨A, hA, hxA, hAO⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := O) hxO
    have hAO' : A ≤ O := hAO
    exact ⟨A, hA, hxA, hAO'.trans inf_le_left, hAO'.trans inf_le_right⟩
  choose A hA hxA hAW hAV using hO
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxA x⟩)
  have hc : ⨆ i : t, A i = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  refine ⟨affineCoverOfOpens (fun i : t => A i) (fun i => hA i) hc, fun i : t => W.idx i.1,
    fun i : t => V.idx (b i.1), inferInstanceAs (Finite t), fun i : t => ?_, fun i : t => ?_,
    fun i : t => ⟨i.1, ?_⟩⟩
  · rw [coverOpens_affineCoverOfOpens]
    exact hAW i.1
  · rw [coverOpens_affineCoverOfOpens]
    exact hAV i.1
  · rw [coverOpens_affineCoverOfOpens]
    exact hxA i.1


end Langlands.AlgebraicGeometry.AffineCechDeRham
