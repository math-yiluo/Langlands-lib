import Langlands.AbelianScheme.CrossCupInjective
import Langlands.AbelianScheme.RefinedProjectionPullback
import Langlands.AbelianScheme.ArtinianDeRhamPullback
import Langlands.AbelianScheme.ProductReductionMap

/-! # Tensors refining to first Chern classes under reduced morphisms -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B A' B' : AbelianScheme (Spec (CommRingCat.of R))}
  (a : quotientBaseChange I A' ⟶ quotientBaseChange I A)
  (b : quotientBaseChange I B' ⟶ quotientBaseChange I B)
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (U' : Scheme.AffineOpenCover.{u} A'.X.left) (V' : Scheme.AffineOpenCover.{u} B'.X.left)
  [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀]

local notation "hP" => abelianProductIsPullback A B
local notation "hP'" => abelianProductIsPullback A' B'
set_option quotPrecheck false in
local notation "πAB" => (A.X ⊗ B.X).hom
set_option quotPrecheck false in
local notation "πAB'" => (A'.X ⊗ B'.X).hom

variable (nP : quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I)
  (hnP : nP ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))

set_option maxHeartbeats 1000000 in
include hnP in
/-- The degree-one hypothesis of the naturality theorem for the first factor. -/
theorem refinedFirstPullback_reduced
    (h₁ : nP ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a)
    (E : CompatibleDeRhamCharts a U' U)
    (V₁ : Scheme.AffineOpenCover.{u} (A.X ⊗ B.X).left) [Finite V₁.I₀]
    (ρ : V₁.I₀ → (productAffineCover (hP) U V).I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover (hP) U V) (ρ k))
    (V₁' : Scheme.AffineOpenCover.{u} (A'.X ⊗ B'.X).left) [Finite V₁'.I₀]
    (ρ' : V₁'.I₀ → (productAffineCover (hP') U' V').I₀)
    (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover (hP') U' V') (ρ' k))
    (γ : V₁'.I₀ → V₁.I₀)
    (hγ : ∀ k, quotientReductionMap (πAB') I ⁻¹ᵁ coverOpens V₁' k ≤
      (nP ≫ quotientReductionMap (πAB) I) ⁻¹ᵁ coverOpens V₁ (γ k)) :
    (refinedFirstPullback (πP := πAB') rfl (hP') U' V' V₁' ρ' hρ').comp (E.pullbackH1 hI) =
      (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
        (refinedFirstPullback (πP := πAB) rfl (hP) U V V₁ ρ hρ) :=
  refinedProjectionPullback_reduced I hI
    (pullback.fst A.X.hom B.X.hom) rfl (pullback.fst A'.X.hom B'.X.hom) rfl
    (fstReduction A B I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (fstReduction A' B' I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (hom a) (hom_quotient_over a) nP hnP h₁ U U'
    (productAffineCover (hP) U V) (productAffineCover (hP') U' V')
    Prod.fst (productAffineCover_le_fstPreimage (hP) U V)
    Prod.fst (productAffineCover_le_fstPreimage (hP') U' V')
    E.index E.le_preimage V₁ ρ hρ V₁' ρ' hρ' γ hγ

set_option maxHeartbeats 1000000 in
include hnP in
/-- The degree-one hypothesis of the naturality theorem for the second factor. -/
theorem refinedSecondPullback_reduced
    (h₂ : nP ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b)
    (E : CompatibleDeRhamCharts b V' V)
    (V₁ : Scheme.AffineOpenCover.{u} (A.X ⊗ B.X).left) [Finite V₁.I₀]
    (ρ : V₁.I₀ → (productAffineCover (hP) U V).I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover (hP) U V) (ρ k))
    (V₁' : Scheme.AffineOpenCover.{u} (A'.X ⊗ B'.X).left) [Finite V₁'.I₀]
    (ρ' : V₁'.I₀ → (productAffineCover (hP') U' V').I₀)
    (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover (hP') U' V') (ρ' k))
    (γ : V₁'.I₀ → V₁.I₀)
    (hγ : ∀ k, quotientReductionMap (πAB') I ⁻¹ᵁ coverOpens V₁' k ≤
      (nP ≫ quotientReductionMap (πAB) I) ⁻¹ᵁ coverOpens V₁ (γ k)) :
    (refinedSecondPullback (πP := πAB') rfl (hP') U' V' V₁' ρ' hρ').comp (E.pullbackH1 hI) =
      (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
        (refinedSecondPullback (πP := πAB) rfl (hP) U V V₁ ρ hρ) :=
  refinedProjectionPullback_reduced I hI
    (pullback.snd A.X.hom B.X.hom) (snd_comp_eq A B) (pullback.snd A'.X.hom B'.X.hom)
    (snd_comp_eq A' B')
    (sndReduction A B I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (sndReduction A' B' I) (reductionMap_snd I _ _) (reductionMap_fst I _ _)
    (hom b) (hom_quotient_over b) nP hnP h₂ V V'
    (productAffineCover (hP) U V) (productAffineCover (hP') U' V')
    Prod.snd (productAffineCover_le_sndPreimage (hP) U V)
    Prod.snd (productAffineCover_le_sndPreimage (hP') U' V')
    E.index E.le_preimage V₁ ρ hρ V₁' ρ' hρ' γ hγ

variable (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
  (L' : Langlands.AlgebraicGeometry.Picard.LineBundle (A'.X ⊗ B'.X).left)

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πAB) rfl (hP) U V
set_option quotPrecheck false in
local notation "κ'" => crossCupH1 (πP := πAB') rfl (hP') U' V'

set_option maxHeartbeats 2000000 in
include hnP in
/-- The tensor of corrected pullbacks on compatible covers of the factors
carries a tensor refining to the first Chern class of the target bundle to
one refining to that of the source bundle. -/
theorem refinesToFirstChern_compatiblePullback
    (h₁ : nP ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a)
    (h₂ : nP ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b)
    (iso : (Scheme.Modules.pullback (quotientReductionMap (πAB') I)).obj L'.obj ≅
      (Scheme.Modules.pullback (nP ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (Ea : Scheme.AffineOpenCover.{u} A'.X.left) (Eb : Scheme.AffineOpenCover.{u} B'.X.left)
    [Finite Ea.I₀] [Finite Eb.I₀]
    (ca : CompatibleDeRhamCharts a Ea U) (cb : CompatibleDeRhamCharts b Eb V)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t)) :
    RefinesToFirstChern (πAB') (productAffineCover (hP') Ea Eb) L'
      (crossCupH1 (πP := πAB') rfl (hP') Ea Eb
        (TensorProduct.map (ca.pullbackH1 hI) (cb.pullbackH1 hI) t)) := by
  exact RefinesToFirstChern.crossCupH1_of_reduction I hI rfl (hP) rfl (hP') U V Ea Eb
    (hcomp := QuasiCompact.compactSpace_of_compactSpace (πAB'))
    (ca.pullbackH1 hI) (cb.pullbackH1 hI) L L' nP hnP iso
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedFirstPullback_reduced hI a U V Ea Eb
      nP hnP h₁ ca V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedSecondPullback_reduced hI b U V Ea Eb
      nP hnP h₂ cb V₁ ρ hρ V₁' ρ' hρ' γ hγ) t ht

set_option maxHeartbeats 1000000 in
omit [IsArtinianRing R] [Algebra ℚ R] in
/-- Refining a tensor that refines to a first Chern class keeps the property. -/
theorem refinesToFirstChern_refinement
    (Ea : Scheme.AffineOpenCover.{u} A'.X.left) (Eb : Scheme.AffineOpenCover.{u} B'.X.left)
    [Finite Ea.I₀] [Finite Eb.I₀]
    (α : Ea.I₀ → U'.I₀) (hα : ∀ i, coverOpens Ea i ≤ coverOpens U' (α i))
    (β : Eb.I₀ → V'.I₀) (hβ : ∀ i, coverOpens Eb i ≤ coverOpens V' (β i))
    (t' : H1 A'.X.hom U' ⊗[R] H1 B'.X.hom V')
    (ht' : RefinesToFirstChern (πAB') (productAffineCover (hP') U' V') L' (κ' t')) :
    RefinesToFirstChern (πAB') (productAffineCover (hP') Ea Eb) L'
      (crossCupH1 (πP := πAB') rfl (hP') Ea Eb (TensorProduct.map
        ((CompatibleDeRhamCharts.ofRefinement (I := I) α hα).pullbackH1 hI)
        ((CompatibleDeRhamCharts.ofRefinement (I := I) β hβ).pullbackH1 hI) t')) := by
  obtain ⟨n, hn, ⟨E'⟩⟩ := exists_abelianProductFrame A' B'
  have hr := RefinesToFirstChern.refine (πAB') E' (productAffineCover (hP') U' V')
    (productAffineCover (hP') Ea Eb) L' (Prod.map α β)
    (productAffineCover_refine (hP') U' V' Ea Eb α hα β hβ) ht'
  have k := refinementH2_crossCupH1 (πP := πAB') rfl (hP') U' V' Ea Eb α hα β hβ t'
  have hm : TensorProduct.map ((CompatibleDeRhamCharts.ofRefinement (I := I) α hα).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) β hβ).pullbackH1 hI) =
      TensorProduct.map (schemePullbackH1 (𝟙 A'.X.left) (Category.id_comp A'.X.hom) α hα)
        (schemePullbackH1 (𝟙 B'.X.left) (Category.id_comp B'.X.hom) β hβ) :=
    congrArg₂ TensorProduct.map (CompatibleDeRhamCharts.pullbackH1_ofRefinement hI α hα)
      (CompatibleDeRhamCharts.pullbackH1_ofRefinement hI β hβ)
  exact (congrArg (fun F : H1 A'.X.hom U' ⊗[R] H1 B'.X.hom V' →ₗ[R] H1 A'.X.hom Ea ⊗[R] H1 B'.X.hom Eb =>
      RefinesToFirstChern (πAB') (productAffineCover (hP') Ea Eb) L'
        (crossCupH1 (πP := πAB') rfl (hP') Ea Eb (F t'))) hm).mpr
    ((congrArg (RefinesToFirstChern (πAB') (productAffineCover (hP') Ea Eb) L') k).mp hr)

set_option maxHeartbeats 1000000 in
include hnP in
/-- Let a morphism of the square-zero reductions of two products of abelian
schemes reduce the product of two reduced morphisms of the factors, and let
it identify the reduction of a line bundle on the source product with the
pullback of a line bundle on the target product. Then the tensor of the
corrected degree-one pullbacks on arbitrary finite affine covers sends the
tensor whose cross cup product refines to the first Chern class of the target
bundle to the one refining to that of the source bundle. -/
theorem tensorMap_deRhamPullbackH1_eq_of_firstChern
    (h₁ : nP ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a)
    (h₂ : nP ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b)
    (iso : (Scheme.Modules.pullback (quotientReductionMap (πAB') I)).obj L'.obj ≅
      (Scheme.Modules.pullback (nP ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V) (t' : H1 A'.X.hom U' ⊗[R] H1 B'.X.hom V')
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t))
    (ht' : RefinesToFirstChern (πAB') (productAffineCover (hP') U' V') L' (κ' t')) :
    TensorProduct.map (deRhamPullbackH1 hI U' U a) (deRhamPullbackH1 hI V' V b) t = t' := by
  have : CompactSpace A'.X.left := QuasiCompact.compactSpace_of_compactSpace A'.X.hom
  have : CompactSpace B'.X.left := QuasiCompact.compactSpace_of_compactSpace B'.X.hom
  obtain ⟨Ea⟩ := nonempty_reducedChartRefinement A'.X.hom I hI
    (hom a ≫ quotientReductionMap A.X.hom I) U' U
  obtain ⟨Eb⟩ := nonempty_reducedChartRefinement B'.X.hom I hI
    (hom b ≫ quotientReductionMap B.X.hom I) V' V
  let ca : CompatibleDeRhamCharts a Ea.cover U := ⟨Ea.targetIndex, Ea.targetLE⟩
  let cb : CompatibleDeRhamCharts b Eb.cover V := ⟨Eb.targetIndex, Eb.targetLE⟩
  have c₁ := refinesToFirstChern_compatiblePullback (hI := hI) (a := a) (b := b) (U := U) (V := V)
    (nP := nP) (hnP := hnP) (L := L) (L' := L') h₁ h₂ iso Ea.cover Eb.cover ca cb t ht
  have c₂ := refinesToFirstChern_refinement (hI := hI) (U' := U') (V' := V') (L' := L')
    Ea.cover Eb.cover Ea.sourceIndex Ea.sourceLE Eb.sourceIndex Eb.sourceLE t' ht'
  have heq := crossCupH1_firstChern_unique A' B' Ea.cover Eb.cover L' _ _ c₁ c₂
  have hra := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI
    Ea.sourceIndex Ea.sourceLE
  have hrb := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI
    Eb.sourceIndex Eb.sourceLE
  have hda := deRhamPullbackH1_on_refinement hI U' U a Ea
  have hdb := deRhamPullbackH1_on_refinement hI V' V b Eb
  have hinj : Function.Injective (TensorProduct.map
      ((CompatibleDeRhamCharts.ofRefinement (I := I) Ea.sourceIndex Ea.sourceLE).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) Eb.sourceIndex Eb.sourceLE).pullbackH1 hI)) :=
    fun x y h => (TensorProduct.congr (LinearEquiv.ofBijective _ hra)
      (LinearEquiv.ofBijective _ hrb)).injective h
  apply hinj
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hda, hdb]
  exact heq

end Langlands.AbelianScheme
