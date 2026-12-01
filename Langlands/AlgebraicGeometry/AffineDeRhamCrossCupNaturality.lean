import Langlands.AlgebraicGeometry.AffineDeRhamProductCrossCupH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamOfMorphismDegreeTwo
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroCup
import Langlands.AlgebraicGeometry.AffineCechDeRhamGlobalComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamChernReduction
import Langlands.AlgebraicGeometry.AffineCechDeRhamReducedComposition
import Langlands.AlgebraicGeometry.AffineCechDeRhamCompatibleCovers
import Langlands.AlgebraicGeometry.AffineCechDeRhamTrivializingRefinement
import Langlands.AlgebraicGeometry.AffineCechDeRhamActualComposition
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementChartIndependence

/-! # Corrected pullback of cross cup products on refinements of product covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] (I : Ideal R) (hI : I * I = ⊥)
  {X Y P X' Y' P' : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  {πX' : X' ⟶ Spec (CommRingCat.of R)} {πY' : Y' ⟶ Spec (CommRingCat.of R)}
  {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {πP' : P' ⟶ Spec (CommRingCat.of R)}
  (hπ' : p₁' ≫ πX' = πP') (hP' : IsPullback p₁' p₂' πX' πY')
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (U' : Scheme.AffineOpenCover.{u} X') (V' : Scheme.AffineOpenCover.{u} Y')
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]
  [IsSeparated πX'] [IsSeparated πY'] [Finite U'.I₀] [Finite V'.I₀]
  [Smooth πX] [Smooth πY] [Smooth πP] [IsSeparated πP]
  [Smooth πX'] [Smooth πY'] [Smooth πP'] [IsSeparated πP']
  (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
  (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
  (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
  (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
  (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
  (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
  {γ : V₁'.I₀ → V₁.I₀} (L : LocalPullbacks (f := πP') (g := πP) (U := V₁') (V := V₁) I γ)
  (fX : H1 πX U →ₗ[R] H1 πX' U') (fY : H1 πY V →ₗ[R] H1 πY' V')

local notation "W" => productAffineCover hP U V
local notation "W'" => productAffineCover hP' U' V'

/-- The first projection pullback followed by refinement. -/
abbrev refinedFirstPullback :=
  (schemePullbackH1 (𝟙 P) (Category.id_comp πP) ρ hρ).comp
    (schemePullbackH1 (U := W) (V := U) p₁ hπ Prod.fst (productAffineCover_le_fstPreimage hP U V))

/-- The second projection pullback followed by refinement. -/
abbrev refinedSecondPullback :=
  (schemePullbackH1 (𝟙 P) (Category.id_comp πP) ρ hρ).comp
    (schemePullbackH1 (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
      (productAffineCover_le_sndPreimage hP U V))

include hI in
/-- If the corrected pullback intertwines the refined projection pullbacks
with the given maps on the factors, then on degree-two total cochains modulo
boundaries it intertwines the refined cross cup products with the tensor of
those maps. -/
theorem crossCupH1_refinement_corrected
    (h₁ : (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX =
      (L.pullbackH1 hI).comp (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (h₂ : (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY =
      (L.pullbackH1 hI).comp (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V) :
    h2ToDegreeTwoQuotient πP' V₁' (refinementH2 πP' W' V₁' ρ' hρ'
        (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX fY t))) =
      L.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁
        (refinementH2 πP W V₁ ρ hρ (crossCupH1 hπ hP U V t))) := by
  let R₀ := LocalPullbacks.ofMorphism I (𝟙 P) (Category.id_comp πP) ρ hρ
  let R₀' := LocalPullbacks.ofMorphism I (𝟙 P') (Category.id_comp πP') ρ' hρ'
  have e₀ : R₀.pullbackH1 hI = schemePullbackH1 (𝟙 P) (Category.id_comp πP) ρ hρ :=
    ofMorphism_pullbackH1_eq_schemePullbackH1 I hI (𝟙 P) (Category.id_comp πP) ρ hρ
  have e₀' : R₀'.pullbackH1 hI = schemePullbackH1 (𝟙 P') (Category.id_comp πP') ρ' hρ' :=
    ofMorphism_pullbackH1_eq_schemePullbackH1 I hI (𝟙 P') (Category.id_comp πP') ρ' hρ'
  let F : H1 πX U ⊗[R] H1 πY V →ₗ[R] (C2 πP' V₁' ⧸ (D1 πP' V₁').range) :=
    (h2ToDegreeTwoQuotient πP' V₁').comp ((refinementH2 πP' W' V₁' ρ' hρ').comp
      ((crossCupH1 hπ' hP' U' V').comp (TensorProduct.map fX fY)))
  let G : H1 πX U ⊗[R] H1 πY V →ₗ[R] (C2 πP' V₁' ⧸ (D1 πP' V₁').range) :=
    (L.degreeTwoQuotientPullback hI).comp ((h2ToDegreeTwoQuotient πP V₁).comp
      ((refinementH2 πP W V₁ ρ hρ).comp (crossCupH1 hπ hP U V)))
  have hFG : F = G := by
    apply TensorProduct.ext'
    intro x y
    change h2ToDegreeTwoQuotient πP' V₁' (refinementH2 πP' W' V₁' ρ' hρ'
        (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX fY (x ⊗ₜ[R] y)))) =
      L.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁
        (refinementH2 πP W V₁ ρ hρ (crossCupH1 hπ hP U V (x ⊗ₜ[R] y))))
    rw [TensorProduct.map_tmul, crossCupH1_tmul, crossCupH1_tmul,
      h2ToDegreeTwoQuotient_refinementH2 I hI, h2ToDegreeTwoQuotient_refinementH2 I hI,
      h2ToDegreeTwoQuotient_cupH1ToH2, h2ToDegreeTwoQuotient_cupH1ToH2,
      ← LocalPullbacks.cupH1_corrected, ← LocalPullbacks.cupH1_corrected,
      ← LocalPullbacks.cupH1_corrected]
    have k₁ := LinearMap.congr_fun h₁ x
    have k₂ := LinearMap.congr_fun h₂ y
    simp only [LinearMap.comp_apply] at k₁ k₂
    rw [e₀, e₀', k₁, k₂]
  exact LinearMap.congr_fun hFG t

omit [Finite V₁.I₀] in
include hI in
/-- Let the first Chern class of a line bundle on the target product, computed
on a refinement of the product cover, be the refined cross cup product of a
tensor. Suppose a morphism of the square-zero reductions of the products
identifies the reduction of a line bundle on the source product with the
pullback of the target bundle, and that its corrected pullback intertwines
the refined projection pullbacks with given maps on the factors, for all
compatible refinements. Then the tensor of these maps sends the tensor to one
whose refined cross cup product is the first Chern class of the source
bundle. -/
theorem exists_firstChernClass_crossCupH1_of_reduction [hcomp : CompactSpace P']
    (LP : Picard.LineBundle P) (LP' : Picard.LineBundle P')
    (nP : quotientReduction πP' I ⟶ quotientReduction πP I)
    (hnP : nP ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (iso : (Scheme.Modules.pullback (quotientReductionMap πP' I)).obj LP'.obj ≅
      (Scheme.Modules.pullback (nP ≫ quotientReductionMap πP I)).obj LP.obj)
    (hX : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (nP ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (nP ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V)
    (ht : ∃ (V₁ : Scheme.AffineOpenCover.{u} P) (_ : Finite V₁.I₀)
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (e : CoverTrivialization V₁ LP),
      refinementH2 πP W V₁ ρ hρ (crossCupH1 hπ hP U V t) = firstChernClass πP V₁ LP e) :
    ∃ (V₁' : Scheme.AffineOpenCover.{u} P') (_ : Finite V₁'.I₀)
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (e' : CoverTrivialization V₁' LP'),
      refinementH2 πP' W' V₁' ρ' hρ' (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX fY t)) =
        firstChernClass πP' V₁' LP' e' := by
  obtain ⟨V₁, hV₁, ρ, hρ, e, hce⟩ := ht
  let r := quotientReductionMap πP I
  let r' := quotientReductionMap πP' I
  have hm : (nP ≫ r) ≫ πP = r' ≫ πP' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hnP, ← pullback.condition]
  obtain ⟨E⟩ := nonempty_reducedChartRefinement πP' I hI (nP ≫ r) W' V₁
  obtain ⟨V₁', β', hfin, hβ', htriv⟩ := exists_trivializingRefinement E.cover
    (fun _ : Unit => LP')
  let e' : CoverTrivialization V₁' LP' := (htriv ()).some
  let ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀ := E.sourceIndex ∘ β'
  have hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens W' (ρ' k) :=
    fun k => (hβ' k).trans (E.sourceLE (β' k))
  let γ : V₁'.I₀ → V₁.I₀ := E.targetIndex ∘ β'
  have hγ : ∀ k, r' ⁻¹ᵁ coverOpens V₁' k ≤ (nP ≫ r) ⁻¹ᵁ coverOpens V₁ (γ k) :=
    fun k => (r'.preimage_mono (hβ' k)).trans (E.targetLE (β' k))
  refine ⟨V₁', hfin, ρ', hρ', e', ?_⟩
  let Lc := localPullbacksOfReduction πP' I hI (nP ≫ r) hm γ hγ
  apply h2ToDegreeTwoQuotient_injective πP' V₁'
  rw [crossCupH1_refinement_corrected I hI hπ hP hπ' hP' U V U' V' V₁ ρ hρ V₁' ρ' hρ' Lc fX fY
    (hX V₁ ρ hρ V₁' ρ' hρ' γ hγ) (hY V₁ ρ hρ V₁' ρ' hρ' γ hγ) t, hce]
  change Lc.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁ ((boundariesTwo πP V₁).mkQ
      ⟨firstChernCocycle πP V₁ LP e, firstChernCocycle_mem_cocyclesTwo πP V₁ LP e⟩)) =
    h2ToDegreeTwoQuotient πP' V₁' ((boundariesTwo πP' V₁').mkQ
      ⟨firstChernCocycle πP' V₁' LP' e', firstChernCocycle_mem_cocyclesTwo πP' V₁' LP' e'⟩)
  rw [h2ToDegreeTwoQuotient_class, h2ToDegreeTwoQuotient_class]
  exact degreeTwoQuotientPullback_firstChern_of_pullbackIso I hI (nP ≫ r) hm γ hγ iso e' e

omit [Finite V₁.I₀] in
include hI in
/-- `exists_firstChernClass_crossCupH1_of_reduction`, stated with
`RefinesToFirstChern`. -/
theorem RefinesToFirstChern.crossCupH1_of_reduction [hcomp : CompactSpace P']
    (LP : Picard.LineBundle P) (LP' : Picard.LineBundle P')
    (nP : quotientReduction πP' I ⟶ quotientReduction πP I)
    (hnP : nP ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (iso : (Scheme.Modules.pullback (quotientReductionMap πP' I)).obj LP'.obj ≅
      (Scheme.Modules.pullback (nP ≫ quotientReductionMap πP I)).obj LP.obj)
    (hX : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (nP ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (nP ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nP hnP γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V)
    (ht : RefinesToFirstChern πP W LP (crossCupH1 hπ hP U V t)) :
    RefinesToFirstChern πP' W' LP' (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX fY t)) :=
  exists_firstChernClass_crossCupH1_of_reduction I hI hπ hP hπ' hP' U V U' V' fX fY LP LP' nP hnP
    iso hX hY t ht

section Refinement

variable (U₂ : Scheme.AffineOpenCover.{u} X) (V₂ : Scheme.AffineOpenCover.{u} Y)
  [Finite U₂.I₀] [Finite V₂.I₀]
  (a : U₂.I₀ → U.I₀) (ha : ∀ i, coverOpens U₂ i ≤ coverOpens U (a i))
  (b : V₂.I₀ → V.I₀) (hb : ∀ j, coverOpens V₂ j ≤ coverOpens V (b j))

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] [Smooth πX] [Smooth πY]
  [Smooth πP] [IsSeparated πP] [Finite U₂.I₀] [Finite V₂.I₀] in
include ha hb in
/-- A product of refinements refines the product cover. -/
lemma productAffineCover_refine (ij : U₂.I₀ × V₂.I₀) :
    coverOpens (productAffineCover hP U₂ V₂) ij ≤ coverOpens W (Prod.map a b ij) := by
  rw [coverOpens_productAffineCover, coverOpens_productAffineCover]
  exact inf_le_inf (p₁.preimage_mono (ha ij.1)) (p₂.preimage_mono (hb ij.2))

/-- Refinement of a cross cup product is the cross cup product of the
refined factors. -/
theorem refinementH2_crossCupH1 (t : H1 πX U ⊗[R] H1 πY V) :
    refinementH2 πP W (productAffineCover hP U₂ V₂) (Prod.map a b)
        (productAffineCover_refine hP U V U₂ V₂ a ha b hb) (crossCupH1 hπ hP U V t) =
      crossCupH1 hπ hP U₂ V₂ (TensorProduct.map
        (schemePullbackH1 (𝟙 X) (Category.id_comp πX) a ha)
        (schemePullbackH1 (𝟙 Y) (Category.id_comp πY) b hb) t) := by
  have hbot : (⊥ : Ideal R) * ⊥ = ⊥ := Ideal.bot_mul _
  let W₂ := productAffineCover hP U₂ V₂
  let L := LocalPullbacks.ofMorphism (U := W₂) (V := W) (⊥ : Ideal R) (𝟙 P) (Category.id_comp πP)
    (Prod.map a b) (productAffineCover_refine hP U V U₂ V₂ a ha b hb)
  have eL : L.pullbackH1 hbot = schemePullbackH1 (U := W₂) (V := W) (𝟙 P) (Category.id_comp πP)
      (Prod.map a b) (productAffineCover_refine hP U V U₂ V₂ a ha b hb) :=
    ofMorphism_pullbackH1_eq_schemePullbackH1 (U := W₂) (V := W) ⊥ hbot (𝟙 P)
      (Category.id_comp πP) (Prod.map a b) (productAffineCover_refine hP U V U₂ V₂ a ha b hb)
  have h₁ : (refinedFirstPullback hπ hP U₂ V₂ W₂ id (fun _ => le_rfl)).comp
        (schemePullbackH1 (𝟙 X) (Category.id_comp πX) a ha) =
      (L.pullbackH1 hbot).comp (refinedFirstPullback hπ hP U V W id (fun _ => le_rfl)) := by
    rw [eL]
    simp only [refinedFirstPullback]
    rw [schemePullbackH1_comp, schemePullbackH1_comp, schemePullbackH1_comp, schemePullbackH1_comp]
    exact schemePullbackH1_congr _ _ _ _ (by simp) _ _ rfl _ _
  have h₂ : (refinedSecondPullback hπ hP U₂ V₂ W₂ id (fun _ => le_rfl)).comp
        (schemePullbackH1 (𝟙 Y) (Category.id_comp πY) b hb) =
      (L.pullbackH1 hbot).comp (refinedSecondPullback hπ hP U V W id (fun _ => le_rfl)) := by
    rw [eL]
    simp only [refinedSecondPullback]
    rw [schemePullbackH1_comp, schemePullbackH1_comp, schemePullbackH1_comp, schemePullbackH1_comp]
    exact schemePullbackH1_congr _ _ _ _ (by simp) _ _ rfl _ _
  have key := crossCupH1_refinement_corrected ⊥ hbot hπ hP hπ hP U V U₂ V₂ W id (fun _ => le_rfl)
    W₂ id (fun _ => le_rfl) L _ _ h₁ h₂ t
  rw [refinementH2_id, refinementH2_id] at key
  apply h2ToDegreeTwoQuotient_injective πP W₂
  rw [key, h2ToDegreeTwoQuotient_refinementH2 ⊥ hbot]

end Refinement

end Langlands.AlgebraicGeometry.AffineCechDeRham
