import StacksFrontier.AlgebraicGeometry.LocallyProjectiveHProjective.Sym
import Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOneAmpleProof
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers

/-! # Affine neighborhoods of a finite support in a projective family -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationQuotient
variable {S X Y : Scheme.{u}} (y : Y ⟶ S) (i : X ⟶ Y)

private lemma affine_in_preimage (hy : StacksIsProjective y) (U : S.Opens)
    (hU : IsAffineOpen U) (F : Set Y) (hf : F.Finite) (hle : F ⊆ y ⁻¹ᵁ U) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ V ≤ y ⁻¹ᵁ U ∧ F ⊆ V := by
  obtain ⟨n, j, hj, -⟩ :=
    Stacks.LocallyProjectiveHProjective.isProjectiveMorphism_morphismRestrict_of_isProjective hy hU
  have : IsAffine U.toScheme := hU
  let W := y ⁻¹ᵁ U
  let g : W.toScheme ⟶ ProjectiveSpace (ULift.{u} ℤ) n :=
    j ≫ pullback.snd (terminal.from U.toScheme) (terminal.from (projectiveSpaceAtUniverse n))
  have : IsAffineHom g := by
    dsimp only [g]
    infer_instance
  obtain ⟨L, _, hL⟩ := projectiveSpaceTwistOneAmple (ULift.{u} ℤ) n
  obtain ⟨A, hA, hFA, -⟩ := Picard.exists_isAffineOpen_of_finite_of_ample _ L hL
    (g '' (W.ι ⁻¹' F)) ⊤ ((hf.preimage W.ι.isOpenEmbedding.injective.injOn).image g)
    (Set.subset_univ _)
  refine ⟨W.ι ''ᵁ (g ⁻¹ᵁ A), (hA.preimage g).image_of_isOpenImmersion W.ι, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · intro z hz
    exact ⟨⟨z, hle hz⟩, hFA ⟨⟨z, hle hz⟩, hz, rfl⟩, rfl⟩

lemma affine_neighborhood (hy : StacksIsProjective y) [IsFinite (i ≫ y)] (s : S) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ ∃ V : Y.Opens, IsAffineOpen V ∧
      V ≤ y ⁻¹ᵁ U ∧ i ⁻¹ᵁ V = (i ≫ y) ⁻¹ᵁ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hs, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let p := i ≫ y
  obtain ⟨V, hV, hle, hF⟩ := affine_in_preimage y hy U hU _
    ((p.finite_preimage_singleton s).image i) (by
      rintro _ ⟨z, hz, rfl⟩
      change p z = s at hz
      change p z ∈ U
      rwa [hz])
  let W : S.Opens := ⟨(p '' (i ⁻¹ᵁ V : Set X)ᶜ)ᶜ,
    (p.isClosedMap _ (i ⁻¹ᵁ V).isOpen.isClosed_compl).isOpen_compl⟩
  have hsW : s ∈ W := by
    rintro ⟨z, hz, hz'⟩
    exact hz (hF ⟨z, hz', rfl⟩)
  obtain ⟨r, hr, hsr⟩ := hU.exists_basicOpen_le (V := W) ⟨s, hsW⟩ hs
  refine ⟨S.basicOpen r, hU.basicOpen r, hsr, V ⊓ y ⁻¹ᵁ S.basicOpen r, ?_, inf_le_right, ?_⟩
  · rw [← Scheme.basicOpen_appLE y V U hle r]
    exact hV.basicOpen _
  · ext z
    change (i z ∈ V ∧ p z ∈ S.basicOpen r) ↔ p z ∈ S.basicOpen r
    refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
    by_contra hn
    exact hr hz ⟨z, hn, rfl⟩

end Langlands.AlgebraicGeometry.NormalizationQuotient
