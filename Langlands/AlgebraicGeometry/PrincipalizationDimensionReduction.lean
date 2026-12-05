import Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.AlgebraicGeometry.NormalCrossingsComplementLocal
import Langlands.AlgebraicGeometry.Principalization
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Topology.Connected.Clopen

/-! # Reduction of principalization to constant relative dimension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry

/-- Principalization in the form of supports for smooth complex schemes of constant
relative dimension. -/
def PrincipalizationConstantRelativeDimensionStatement : Prop :=
  ∀ (n : ℕ) (Y : Over (Spec (.of ℂ))) [SmoothOfRelativeDimension n Y.hom]
      [QuasiCompact Y.hom] (V : Y.left.Opens),
    Dense (V : Set Y.left) →
      ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (π : R ⟶ Y) (_ : IsProper π.left),
        IsIso (π.left ∣_ V) ∧
          IsStrictNormalCrossingsComplement
            (Over.homMk (π.left ⁻¹ᵁ V).ι rfl :
              Over.mk ((π.left ⁻¹ᵁ V).ι ≫ R.hom) ⟶ R)

set_option maxHeartbeats 600000 in
/-- Principalization in each constant relative dimension implies principalization for an
arbitrary smooth complex scheme of finite type. -/
theorem principalization_of_constantRelativeDimension
    (h : PrincipalizationConstantRelativeDimensionStatement) : PrincipalizationStatement := by
  classical
  intro Y _ _ V hV
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := ⟨⟩
  let C := _root_.ConnectedComponents Y.left
  choose repr hrepr using (ConnectedComponents.surjective_coe (α := Y.left))
  let U (i : C) : Y.left.Opens :=
    ⟨ConnectedComponents.mk ⁻¹' {i}, by
      rw [← hrepr i, connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent_of_noetherianSpace (repr i)⟩
  have hcov : (⨆ i, U i) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact Opens.mem_iSup.mpr ⟨(x : C), rfl⟩
  let 𝒰 := Y.left.openCoverOfIsOpenCover U hcov
  let Y' (i : C) := Over.mk ((U i).ι ≫ Y.hom)
  let V' (i : C) := (U i).ι ⁻¹ᵁ V
  have hex (i : C) :
      ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (π : R ⟶ Y' i) (_ : IsProper π.left),
        IsIso (π.left ∣_ V' i) ∧
          IsStrictNormalCrossingsComplement
            (Over.homMk (π.left ⁻¹ᵁ V' i).ι rfl :
              Over.mk ((π.left ⁻¹ᵁ V' i).ι ≫ R.hom) ⟶ R) := by
    have hU : (U i : Set Y.left) = connectedComponent (repr i) := by
      change ConnectedComponents.mk ⁻¹' {i} = _
      conv_lhs => rw [← hrepr i]
      exact connectedComponents_preimage_singleton
    have hconn : ConnectedSpace (Y' i).left :=
      isConnected_iff_connectedSpace.mp (hU.symm ▸ isConnected_connectedComponent)
    have : Smooth (Y' i).hom := inferInstanceAs (Smooth ((U i).ι ≫ Y.hom))
    have : QuasiCompact (Y' i).hom := inferInstanceAs (QuasiCompact ((U i).ι ≫ Y.hom))
    obtain ⟨n, hn⟩ := smoothConnectedRelativeDimension (Y' i).left _ (Y' i).hom
      inferInstance hconn
    have := hn
    exact h n (Y' i) (V' i) (hV.preimage (U i).ι.isOpenEmbedding.isOpenMap)
  choose R hs π hp hi hsnc using hex
  let A (i : C) : Scheme := (R i).left
  let inc := Sigma.ι A
  let p : (∐ A) ⟶ Y.left := Sigma.desc fun i ↦ (π i).left ≫ (U i).ι
  let P := Over.mk (Sigma.desc fun i ↦ (R i).hom)
  have hpcomp (i : C) : inc i ≫ p = (π i).left ≫ (U i).ι := Sigma.ι_comp_desc _ _
  have hstruct (i : C) : inc i ≫ P.hom = (R i).hom := Sigma.ι_comp_desc _ _
  have hSmooth : Smooth P.hom := FiniteCoproduct.smooth_sigmaDesc A _ hs
  let πP : P ⟶ Y := Over.homMk p (by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, hpcomp, Category.assoc, hstruct]
    exact Over.w (π i))
  have hmem (i : C) (x : A i) : p (inc i x) ∈ U i := by
    rw [← Scheme.Hom.comp_apply, hpcomp]
    exact ((π i).left x).2
  have hpb (i : C) : IsPullback (π i).left (inc i) (U i).ι p := by
    apply IsOpenImmersion.isPullback _ _ _ _ (hpcomp i)
    rw [Scheme.Opens.opensRange_ι]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk A).surjective x
      rw [sigmaMk_mk] at hx ⊢
      change (p (inc j y) : C) = i at hx
      have hy : (p (inc j y) : C) = j := hmem j y
      obtain rfl : j = i := hy.symm.trans hx
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact hmem i y
  have hpProper : IsProper p := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰
    intro i
    change C at i
    change IsProper (pullback.snd p (U i).ι)
    rw [← (hpb i).flip.isoPullback_inv_snd]
    have := hp i
    infer_instance
  have hpre (i : C) : inc i ⁻¹ᵁ (p ⁻¹ᵁ V) = (π i).left ⁻¹ᵁ V' i := by
    rw [← Scheme.Hom.comp_preimage, hpcomp, Scheme.Hom.comp_preimage]
  refine ⟨P, hSmooth, πP, hpProper, ?_, ?_⟩
  · change IsIso (p ∣_ V)
    apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
      (𝒰.restrict V)
    intro i
    change C at i
    change IsIso (pullback.snd (p ∣_ V) ((U i).ι ∣_ V))
    have hpbV := Scheme.Hom.isPullback_resLE (hpb i) (US := V) (UT := p ⁻¹ᵁ V) (UX := V' i)
      le_rfl le_rfl (UY := (π i).left ⁻¹ᵁ V' i) (by rw [hpre, inf_idem])
    simp only [V', Scheme.Hom.resLE_eq_morphismRestrict] at hpbV
    rw [← hpbV.flip.isoPullback_inv_snd]
    have := hi i
    infer_instance
  · let j : Over.mk ((p ⁻¹ᵁ V).ι ≫ P.hom) ⟶ P := Over.homMk (p ⁻¹ᵁ V).ι rfl
    change IsStrictNormalCrossingsComplement j
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (p ⁻¹ᵁ V).ι)
    apply IsStrictNormalCrossingsComplement.of_openCover j (sigmaOpenCover A)
    intro i
    change C at i
    have hloc : inc i ⁻¹ᵁ (p ⁻¹ᵁ V).ι.opensRange = (π i).left ⁻¹ᵁ V' i := by
      rw [Scheme.Opens.opensRange_ι, hpre]
    change IsStrictNormalCrossingsComplement
      (Over.homMk (inc i ⁻¹ᵁ (p ⁻¹ᵁ V).ι.opensRange).ι rfl :
        Over.mk ((inc i ⁻¹ᵁ (p ⁻¹ᵁ V).ι.opensRange).ι ≫ inc i ≫ P.hom) ⟶
          Over.mk (inc i ≫ P.hom))
    rw [hloc, hstruct]
    exact hsnc i

end Langlands.AlgebraicGeometry
