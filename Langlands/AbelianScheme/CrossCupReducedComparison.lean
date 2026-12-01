import Langlands.AbelianScheme.CrossCupReducedNaturality
import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupComparison

/-! # Tensors refining to a first Chern class under two reduced morphisms -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B A' B' : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (U' : Scheme.AffineOpenCover.{u} A'.X.left) (V' : Scheme.AffineOpenCover.{u} B'.X.left)
  [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀]

local notation "hP" => abelianProductIsPullback A B
local notation "hP'" => abelianProductIsPullback A' B'
set_option quotPrecheck false in
local notation "πAB" => (A.X ⊗ B.X).hom
set_option quotPrecheck false in
local notation "πAB'" => (A'.X ⊗ B'.X).hom

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πAB) rfl (hP) U V

variable (a₁ a₂ : quotientBaseChange I A' ⟶ quotientBaseChange I A)
  (b₁ b₂ : quotientBaseChange I B' ⟶ quotientBaseChange I B)
  (n₁ n₂ : quotientReduction (A'.X ⊗ B'.X).hom I ⟶ quotientReduction (A.X ⊗ B.X).hom I)
  (hn₁ : n₁ ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))
  (hn₂ : n₂ ≫ pullback.snd (A.X ⊗ B.X).hom (quotientBaseMap I) =
    pullback.snd (A'.X ⊗ B'.X).hom (quotientBaseMap I))

set_option maxHeartbeats 5000000 in
include hn₁ hn₂ in
/-- `tensorMap_deRhamPullbackH1_eq_of_pullbackIso` on covers of the source
factors carrying compatible chart assignments for both pairs of maps. -/
theorem tensorMap_compatiblePullback_eq_of_pullbackIso
    (h₁₁ : n₁ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₁)
    (h₁₂ : n₁ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₁)
    (h₂₁ : n₂ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₂)
    (h₂₂ : n₂ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₂)
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap (πAB) I)).obj L.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (Ea : Scheme.AffineOpenCover.{u} A'.X.left) (Eb : Scheme.AffineOpenCover.{u} B'.X.left)
    [Finite Ea.I₀] [Finite Eb.I₀]
    (ca₁ : CompatibleDeRhamCharts a₁ Ea U) (ca₂ : CompatibleDeRhamCharts a₂ Ea U)
    (cb₁ : CompatibleDeRhamCharts b₁ Eb V) (cb₂ : CompatibleDeRhamCharts b₂ Eb V)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (ca₁.pullbackH1 hI) (cb₁.pullbackH1 hI) t =
      TensorProduct.map (ca₂.pullbackH1 hI) (cb₂.pullbackH1 hI) t := by
  obtain ⟨V₁', hfin, ρ', hρ', heq⟩ := exists_refinementH2_crossCupH1_eq_of_pullbackIso I hI
    rfl (hP) rfl (hP') U V Ea Eb
    (hcomp := QuasiCompact.compactSpace_of_compactSpace (πAB'))
    (ca₁.pullbackH1 hI) (ca₂.pullbackH1 hI) (cb₁.pullbackH1 hI) (cb₂.pullbackH1 hI) L
    n₁ n₂ hn₁ hn₂ α
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedFirstPullback_reduced hI a₁ U V Ea Eb
      n₁ hn₁ h₁₁ ca₁ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedSecondPullback_reduced hI b₁ U V Ea Eb
      n₁ hn₁ h₁₂ cb₁ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedFirstPullback_reduced hI a₂ U V Ea Eb
      n₂ hn₂ h₂₁ ca₂ V₁ ρ hρ V₁' ρ' hρ' γ hγ)
    (fun V₁ _ ρ hρ V₁' _ ρ' hρ' γ hγ => refinedSecondPullback_reduced hI b₂ U V Ea Eb
      n₂ hn₂ h₂₂ cb₂ V₁ ρ hρ V₁' ρ' hρ' γ hγ) t ht
  obtain ⟨n, hn, ⟨E'⟩⟩ := exists_abelianProductFrame A' B'
  have hcup := (refinementH2_bijective (πAB') (productAffineCover (hP') Ea Eb)
    V₁' ρ' hρ' E').1 heq
  exact crossCupH1_injective_abelian A' B' Ea Eb hcup

set_option maxHeartbeats 2000000 in
include hn₁ hn₂ in
/-- Let two morphisms of the square-zero reductions of two products of abelian
schemes reduce products of reduced morphisms of the factors, and let them pull a
line bundle on the target product back to isomorphic bundles. Then the two
tensors of corrected degree-one pullbacks agree on the tensor whose cross cup
product refines to the first Chern class of that bundle. -/
theorem tensorMap_deRhamPullbackH1_eq_of_pullbackIso
    (h₁₁ : n₁ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₁)
    (h₁₂ : n₁ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₁)
    (h₂₁ : n₂ ≫ fstReduction A B I = fstReduction A' B' I ≫ hom a₂)
    (h₂₂ : n₂ ≫ sndReduction A B I = sndReduction A' B' I ≫ hom b₂)
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap (πAB) I)).obj L.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap (πAB) I)).obj L.obj)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πAB) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (deRhamPullbackH1 hI U' U a₁) (deRhamPullbackH1 hI V' V b₁) t =
      TensorProduct.map (deRhamPullbackH1 hI U' U a₂) (deRhamPullbackH1 hI V' V b₂) t := by
  have : CompactSpace A'.X.left := QuasiCompact.compactSpace_of_compactSpace A'.X.hom
  have : CompactSpace B'.X.left := QuasiCompact.compactSpace_of_compactSpace B'.X.hom
  -- a common compatible refinement of `U'` for both maps on the first factor
  obtain ⟨Ea₁⟩ := nonempty_reducedChartRefinement A'.X.hom I hI
    (hom a₁ ≫ quotientReductionMap A.X.hom I) U' U
  obtain ⟨Ea₂⟩ := nonempty_reducedChartRefinement A'.X.hom I hI
    (hom a₂ ≫ quotientReductionMap A.X.hom I) Ea₁.cover U
  let σa : Ea₂.cover.I₀ → U'.I₀ := Ea₁.sourceIndex ∘ Ea₂.sourceIndex
  have hσa : ∀ i, coverOpens Ea₂.cover i ≤ coverOpens U' (σa i) :=
    fun i => (Ea₂.sourceLE i).trans (Ea₁.sourceLE (Ea₂.sourceIndex i))
  let τa : Ea₂.cover.I₀ → U.I₀ := Ea₁.targetIndex ∘ Ea₂.sourceIndex
  have hτa : ∀ i, quotientReductionMap A'.X.hom I ⁻¹ᵁ coverOpens Ea₂.cover i ≤
      (hom a₁ ≫ quotientReductionMap A.X.hom I) ⁻¹ᵁ coverOpens U (τa i) :=
    fun i => ((quotientReductionMap A'.X.hom I).preimage_mono (Ea₂.sourceLE i)).trans
      (Ea₁.targetLE (Ea₂.sourceIndex i))
  -- the same on the second factor
  obtain ⟨Eb₁⟩ := nonempty_reducedChartRefinement B'.X.hom I hI
    (hom b₁ ≫ quotientReductionMap B.X.hom I) V' V
  obtain ⟨Eb₂⟩ := nonempty_reducedChartRefinement B'.X.hom I hI
    (hom b₂ ≫ quotientReductionMap B.X.hom I) Eb₁.cover V
  let σb : Eb₂.cover.I₀ → V'.I₀ := Eb₁.sourceIndex ∘ Eb₂.sourceIndex
  have hσb : ∀ i, coverOpens Eb₂.cover i ≤ coverOpens V' (σb i) :=
    fun i => (Eb₂.sourceLE i).trans (Eb₁.sourceLE (Eb₂.sourceIndex i))
  let τb : Eb₂.cover.I₀ → V.I₀ := Eb₁.targetIndex ∘ Eb₂.sourceIndex
  have hτb : ∀ i, quotientReductionMap B'.X.hom I ⁻¹ᵁ coverOpens Eb₂.cover i ≤
      (hom b₁ ≫ quotientReductionMap B.X.hom I) ⁻¹ᵁ coverOpens V (τb i) :=
    fun i => ((quotientReductionMap B'.X.hom I).preimage_mono (Eb₂.sourceLE i)).trans
      (Eb₁.targetLE (Eb₂.sourceIndex i))
  let ca₁ : CompatibleDeRhamCharts a₁ Ea₂.cover U := ⟨τa, hτa⟩
  let ca₂ : CompatibleDeRhamCharts a₂ Ea₂.cover U := ⟨Ea₂.targetIndex, Ea₂.targetLE⟩
  let cb₁ : CompatibleDeRhamCharts b₁ Eb₂.cover V := ⟨τb, hτb⟩
  let cb₂ : CompatibleDeRhamCharts b₂ Eb₂.cover V := ⟨Eb₂.targetIndex, Eb₂.targetLE⟩
  have hda₁ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI).comp
      (deRhamPullbackH1 hI U' U a₁) = ca₁.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI U' U a₁ ⟨Ea₂.cover, σa, hσa, τa, hτa⟩
  have hda₂ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI).comp
      (deRhamPullbackH1 hI U' U a₂) = ca₂.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI U' U a₂
      ⟨Ea₂.cover, σa, hσa, Ea₂.targetIndex, Ea₂.targetLE⟩
  have hdb₁ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI).comp
      (deRhamPullbackH1 hI V' V b₁) = cb₁.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI V' V b₁ ⟨Eb₂.cover, σb, hσb, τb, hτb⟩
  have hdb₂ : ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI).comp
      (deRhamPullbackH1 hI V' V b₂) = cb₂.pullbackH1 hI :=
    deRhamPullbackH1_on_refinement hI V' V b₂
      ⟨Eb₂.cover, σb, hσb, Eb₂.targetIndex, Eb₂.targetLE⟩
  have hmap := tensorMap_compatiblePullback_eq_of_pullbackIso hI U V a₁ a₂ b₁ b₂ n₁ n₂ hn₁ hn₂
    h₁₁ h₁₂ h₂₁ h₂₂ L α Ea₂.cover Eb₂.cover ca₁ ca₂ cb₁ cb₂ t ht
  have hra := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI σa hσa
  have hrb := CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (I := I) hI σb hσb
  have hinj : Function.Injective (TensorProduct.map
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σa hσa).pullbackH1 hI)
      ((CompatibleDeRhamCharts.ofRefinement (I := I) σb hσb).pullbackH1 hI)) :=
    fun x y h => (TensorProduct.congr (LinearEquiv.ofBijective _ hra)
      (LinearEquiv.ofBijective _ hrb)).injective h
  apply hinj
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hda₁, hdb₁, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, hda₂, hdb₂]
  exact hmap

end Langlands.AbelianScheme
