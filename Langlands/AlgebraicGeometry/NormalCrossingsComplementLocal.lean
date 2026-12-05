import Langlands.AlgebraicGeometry.NormalCrossingsComplement
import Mathlib.Topology.JacobsonSpace

/-! # Local criteria for strict normal crossings complements -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry

/-- On a Jacobson scheme, charts at closed points suffice for the strict normal crossings
complement condition. -/
theorem IsStrictNormalCrossingsComplement.of_closedPoints
    {X R : Over (Spec (.of ℂ))} (j : X ⟶ R) [IsOpenImmersion j.left]
    [JacobsonSpace R.left]
    (h : ∀ r ∈ closedPoints R.left,
      ∃ (W : R.left.Opens) (_ : r ∈ W) (n : ℕ) (v : Fin n → Γ(W.toScheme, ⊤))
        (s : Finset (Fin n)),
        Etale (AffineSpace.homOfVector (W.ι ≫ R.hom) v) ∧
          W.ι ⁻¹ᵁ j.left.opensRange = W.toScheme.basicOpen (∏ i ∈ s, v i)) :
    IsStrictNormalCrossingsComplement j := by
  let charts : Set R.left.Opens := {W |
    ∃ (n : ℕ) (v : Fin n → Γ(W.toScheme, ⊤)) (s : Finset (Fin n)),
      Etale (AffineSpace.homOfVector (W.ι ≫ R.hom) v) ∧
        W.ι ⁻¹ᵁ j.left.opensRange = W.toScheme.basicOpen (∏ i ∈ s, v i)}
  let A := sSup charts
  have hA (r : R.left) : r ∈ A := by
    by_contra hr
    obtain ⟨x, hx, hxClosed⟩ := nonempty_inter_closedPoints
      (Z := (A : Set R.left)ᶜ) ⟨r, hr⟩ A.isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨W, hxW, n, v, s, het, hW⟩ := h x hxClosed
    exact hx (Opens.mem_sSup.mpr ⟨W, ⟨n, v, s, het, hW⟩, hxW⟩)
  refine ⟨inferInstance, fun r ↦ ?_⟩
  obtain ⟨W, ⟨n, v, s, het, hW⟩, hrW⟩ := Opens.mem_sSup.mp (hA r)
  exact ⟨W, hrW, n, v, s, het, hW⟩

/-- A strict normal crossings complement may be verified on a Zariski open cover of the
ambient scheme. -/
theorem IsStrictNormalCrossingsComplement.of_openCover
    {X R : Over (Spec (.of ℂ))} (j : X ⟶ R) [IsOpenImmersion j.left]
    (𝒰 : R.left.OpenCover)
    (h : ∀ i : 𝒰.I₀, IsStrictNormalCrossingsComplement
      (Over.homMk (𝒰.f i ⁻¹ᵁ j.left.opensRange).ι rfl :
        Over.mk ((𝒰.f i ⁻¹ᵁ j.left.opensRange).ι ≫ 𝒰.f i ≫ R.hom) ⟶
          Over.mk (𝒰.f i ≫ R.hom))) :
    IsStrictNormalCrossingsComplement j := by
  refine ⟨inferInstance, fun r ↦ ?_⟩
  have hr : r ∈ ⨆ i, (𝒰.f i).opensRange := by rw [𝒰.iSup_opensRange]; exact trivial
  obtain ⟨i, t, rfl⟩ := Opens.mem_iSup.mp hr
  obtain ⟨_, hi⟩ := h i
  obtain ⟨W, htW, n, v, s, het, hW⟩ := hi t
  let e := (𝒰.f i).isoImage W
  let v' := e.inv.appTop ∘ v
  have hw : e.inv ≫ W.ι ≫ 𝒰.f i = (𝒰.f i ''ᵁ W).ι :=
    (𝒰.f i).isoImage_inv_ι W
  change Etale (AffineSpace.homOfVector (W.ι ≫ 𝒰.f i ≫ R.hom) v) at het
  change W.ι ⁻¹ᵁ (𝒰.f i ⁻¹ᵁ j.left.opensRange).ι.opensRange = _ at hW
  rw [Scheme.Opens.opensRange_ι] at hW
  refine ⟨𝒰.f i ''ᵁ W, ⟨t, htW, rfl⟩, n, v', s, ?_, ?_⟩
  · rw [← hw, Category.assoc, Category.assoc, ← AffineSpace.comp_homOfVector]
    infer_instance
  · rw [← hw, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hW,
      Scheme.preimage_basicOpen_top, map_prod]
    rfl

end Langlands.AlgebraicGeometry
