import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupNaturality
import Langlands.AlgebraicGeometry.AffineCechDeRhamChernReductionComparison

/-! # Cross cup products pulled back along two reduced morphisms with isomorphic pullbacks -/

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

variable (fX₁ fX₂ : H1 πX U →ₗ[R] H1 πX' U') (fY₁ fY₂ : H1 πY V →ₗ[R] H1 πY' V')

include hI in
/-- Let a tensor of first de Rham classes have a cross cup product refining to
the first Chern class of a line bundle on the target product. Let two morphisms
of the square-zero reductions of the products pull this bundle back to
isomorphic bundles, and let the corrected pullback along each intertwine the
refined projection pullbacks with given maps on the factors. Then on some
finite affine refinement of the source product cover the two tensors of these
maps send the tensor to tensors with the same refined cross cup product. -/
theorem exists_refinementH2_crossCupH1_eq_of_pullbackIso [hcomp : CompactSpace P']
    (LP : Picard.LineBundle P)
    (n₁ n₂ : quotientReduction πP' I ⟶ quotientReduction πP I)
    (hn₁ : n₁ ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (hn₂ : n₂ ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap πP I)).obj LP.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap πP I)).obj LP.obj)
    (hX₁ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₁ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX₁ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₁ hn₁ γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY₁ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₁ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY₁ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₁ hn₁ γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (hX₂ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₂ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX₂ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₂ hn₂ γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY₂ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₂ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY₂ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₂ hn₂ γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V)
    (ht : RefinesToFirstChern πP (productAffineCover hP U V) LP (crossCupH1 hπ hP U V t)) :
    ∃ (V₁' : Scheme.AffineOpenCover.{u} P') (_ : Finite V₁'.I₀)
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k)),
      refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
          (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX₁ fY₁ t)) =
        refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
          (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX₂ fY₂ t)) := by
  obtain ⟨V₁, hV₁, ρ, hρ, e, hce⟩ := ht
  let r := quotientReductionMap πP I
  let r' := quotientReductionMap πP' I
  have hm₁ : (n₁ ≫ r) ≫ πP = r' ≫ πP' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hn₁, ← pullback.condition]
  have hm₂ : (n₂ ≫ r) ≫ πP = r' ≫ πP' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hn₂, ← pullback.condition]
  obtain ⟨E₁⟩ := nonempty_reducedChartRefinement πP' I hI (n₁ ≫ r)
    (productAffineCover hP' U' V') V₁
  obtain ⟨E₂⟩ := nonempty_reducedChartRefinement πP' I hI (n₂ ≫ r) E₁.cover V₁
  let σ : E₂.cover.I₀ → (productAffineCover hP' U' V').I₀ := E₁.sourceIndex ∘ E₂.sourceIndex
  have hσ : ∀ k, coverOpens E₂.cover k ≤ coverOpens (productAffineCover hP' U' V') (σ k) :=
    fun k => (E₂.sourceLE k).trans (E₁.sourceLE (E₂.sourceIndex k))
  let γ₁ : E₂.cover.I₀ → V₁.I₀ := E₁.targetIndex ∘ E₂.sourceIndex
  have hγ₁ : ∀ k, r' ⁻¹ᵁ coverOpens E₂.cover k ≤ (n₁ ≫ r) ⁻¹ᵁ coverOpens V₁ (γ₁ k) :=
    fun k => (r'.preimage_mono (E₂.sourceLE k)).trans (E₁.targetLE (E₂.sourceIndex k))
  refine ⟨E₂.cover, inferInstance, σ, hσ, ?_⟩
  let L₁ := localPullbacksOfReduction πP' I hI (n₁ ≫ r) hm₁ γ₁ hγ₁
  let L₂ := localPullbacksOfReduction πP' I hI (n₂ ≫ r) hm₂ E₂.targetIndex E₂.targetLE
  apply h2ToDegreeTwoQuotient_injective πP' E₂.cover
  rw [crossCupH1_refinement_corrected I hI hπ hP hπ' hP' U V U' V' V₁ ρ hρ E₂.cover σ hσ L₁
      fX₁ fY₁ (hX₁ V₁ ρ hρ E₂.cover σ hσ γ₁ hγ₁) (hY₁ V₁ ρ hρ E₂.cover σ hσ γ₁ hγ₁) t,
    crossCupH1_refinement_corrected I hI hπ hP hπ' hP' U V U' V' V₁ ρ hρ E₂.cover σ hσ L₂
      fX₂ fY₂ (hX₂ V₁ ρ hρ E₂.cover σ hσ E₂.targetIndex E₂.targetLE)
      (hY₂ V₁ ρ hρ E₂.cover σ hσ E₂.targetIndex E₂.targetLE) t, hce]
  change L₁.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁ ((boundariesTwo πP V₁).mkQ
      ⟨firstChernCocycle πP V₁ LP e, firstChernCocycle_mem_cocyclesTwo πP V₁ LP e⟩)) =
    L₂.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁ ((boundariesTwo πP V₁).mkQ
      ⟨firstChernCocycle πP V₁ LP e, firstChernCocycle_mem_cocyclesTwo πP V₁ LP e⟩))
  rw [h2ToDegreeTwoQuotient_class]
  exact degreeTwoQuotientPullback_firstChern_eq_of_pullbackIso I hI (n₁ ≫ r) (n₂ ≫ r) hm₁ hm₂
    γ₁ E₂.targetIndex hγ₁ E₂.targetLE α e

include hI in
/-- If the corrected pullback carries the refined first projection pullback of
the target to the refined second projection pullback of the source composed with
a map `gX`, and the refined second projection pullback to the refined first one
composed with `gY`, then on degree-two cochains modulo boundaries it carries the
refined cross cup product of a tensor to minus the refined cross cup product of
the interchanged tensor of `gX` and `gY`. -/
theorem crossCupH1_refinement_corrected_swap
    (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
    (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
    (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
    (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
    (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
    (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
    {γ : V₁'.I₀ → V₁.I₀} (L : LocalPullbacks (f := πP') (g := πP) (U := V₁') (V := V₁) I γ)
    (gX : H1 πX U →ₗ[R] H1 πY' V') (gY : H1 πY V →ₗ[R] H1 πX' U')
    (h₁ : (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp gX =
      (L.pullbackH1 hI).comp (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (h₂ : (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp gY =
      (L.pullbackH1 hI).comp (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V) :
    h2ToDegreeTwoQuotient πP' V₁' (refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
        (crossCupH1 hπ' hP' U' V' (TensorProduct.comm R _ _ (TensorProduct.map gX gY t)))) =
      -L.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁
        (refinementH2 πP (productAffineCover hP U V) V₁ ρ hρ (crossCupH1 hπ hP U V t))) := by
  let R₀ := LocalPullbacks.ofMorphism I (𝟙 P) (Category.id_comp πP) ρ hρ
  let R₀' := LocalPullbacks.ofMorphism I (𝟙 P') (Category.id_comp πP') ρ' hρ'
  have e₀ : R₀.pullbackH1 hI = schemePullbackH1 (𝟙 P) (Category.id_comp πP) ρ hρ :=
    ofMorphism_pullbackH1_eq_schemePullbackH1 I hI (𝟙 P) (Category.id_comp πP) ρ hρ
  have e₀' : R₀'.pullbackH1 hI = schemePullbackH1 (𝟙 P') (Category.id_comp πP') ρ' hρ' :=
    ofMorphism_pullbackH1_eq_schemePullbackH1 I hI (𝟙 P') (Category.id_comp πP') ρ' hρ'
  let F : H1 πX U ⊗[R] H1 πY V →ₗ[R] (C2 πP' V₁' ⧸ (D1 πP' V₁').range) :=
    (h2ToDegreeTwoQuotient πP' V₁').comp
      ((refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ').comp
      ((crossCupH1 hπ' hP' U' V').comp
        ((TensorProduct.comm R _ _).toLinearMap.comp (TensorProduct.map gX gY))))
  let G : H1 πX U ⊗[R] H1 πY V →ₗ[R] (C2 πP' V₁' ⧸ (D1 πP' V₁').range) :=
    -(L.degreeTwoQuotientPullback hI).comp ((h2ToDegreeTwoQuotient πP V₁).comp
      ((refinementH2 πP (productAffineCover hP U V) V₁ ρ hρ).comp (crossCupH1 hπ hP U V)))
  have hFG : F = G := by
    apply TensorProduct.ext'
    intro x y
    change h2ToDegreeTwoQuotient πP' V₁' (refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
        (crossCupH1 hπ' hP' U' V' (TensorProduct.comm R _ _ (TensorProduct.map gX gY (x ⊗ₜ[R] y))))) =
      -L.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁
        (refinementH2 πP (productAffineCover hP U V) V₁ ρ hρ (crossCupH1 hπ hP U V (x ⊗ₜ[R] y))))
    rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, crossCupH1_tmul, crossCupH1_tmul,
      cupH1ToH2_swap πP' (productAffineCover hP' U' V'), map_neg, map_neg, neg_inj,
      h2ToDegreeTwoQuotient_refinementH2 I hI, h2ToDegreeTwoQuotient_refinementH2 I hI,
      h2ToDegreeTwoQuotient_cupH1ToH2, h2ToDegreeTwoQuotient_cupH1ToH2,
      ← LocalPullbacks.cupH1_corrected, ← LocalPullbacks.cupH1_corrected,
      ← LocalPullbacks.cupH1_corrected]
    have k₁ := LinearMap.congr_fun h₁ x
    have k₂ := LinearMap.congr_fun h₂ y
    simp only [LinearMap.comp_apply] at k₁ k₂
    rw [e₀, e₀', k₁, k₂]
  exact LinearMap.congr_fun hFG t

include hI in
/-- The variant of `exists_refinementH2_crossCupH1_eq_of_pullbackIso` in which
the second reduced morphism interchanges the two factors of the source product:
its corrected pullback carries the refined first projection pullback of the
target to the refined second projection pullback of the source composed with
`gX`, and the refined second projection pullback to the refined first one
composed with `gY`. Then on some finite affine refinement the refined cross cup
product of the image of the tensor under `fX₁ ⊗ fY₁` is minus that of the
interchanged image under `gX ⊗ gY`. -/
theorem exists_refinementH2_crossCupH1_eq_neg_comm_of_pullbackIso [hcomp : CompactSpace P']
    (LP : Picard.LineBundle P)
    (n₁ n₂ : quotientReduction πP' I ⟶ quotientReduction πP I)
    (hn₁ : n₁ ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (hn₂ : n₂ ≫ pullback.snd πP (quotientBaseMap I) = pullback.snd πP' (quotientBaseMap I))
    (α : (Scheme.Modules.pullback (n₁ ≫ quotientReductionMap πP I)).obj LP.obj ≅
      (Scheme.Modules.pullback (n₂ ≫ quotientReductionMap πP I)).obj LP.obj)
    (gX : H1 πX U →ₗ[R] H1 πY' V') (gY : H1 πY V →ₗ[R] H1 πX' U')
    (hX₁ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₁ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp fX₁ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₁ hn₁ γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY₁ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₁ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp fY₁ =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₁ hn₁ γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (hX₂ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₂ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedSecondPullback hπ' hP' U' V' V₁' ρ' hρ').comp gX =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₂ hn₂ γ hγ).comp
          (refinedFirstPullback hπ hP U V V₁ ρ hρ))
    (hY₂ : ∀ (V₁ : Scheme.AffineOpenCover.{u} P) [Finite V₁.I₀]
      (ρ : V₁.I₀ → (productAffineCover hP U V).I₀)
      (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens (productAffineCover hP U V) (ρ k))
      (V₁' : Scheme.AffineOpenCover.{u} P') [Finite V₁'.I₀]
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k))
      (γ : V₁'.I₀ → V₁.I₀)
      (hγ : ∀ k, quotientReductionMap πP' I ⁻¹ᵁ coverOpens V₁' k ≤
        (n₂ ≫ quotientReductionMap πP I) ⁻¹ᵁ coverOpens V₁ (γ k)),
      (refinedFirstPullback hπ' hP' U' V' V₁' ρ' hρ').comp gY =
        (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI n₂ hn₂ γ hγ).comp
          (refinedSecondPullback hπ hP U V V₁ ρ hρ))
    (t : H1 πX U ⊗[R] H1 πY V)
    (ht : RefinesToFirstChern πP (productAffineCover hP U V) LP (crossCupH1 hπ hP U V t)) :
    ∃ (V₁' : Scheme.AffineOpenCover.{u} P') (_ : Finite V₁'.I₀)
      (ρ' : V₁'.I₀ → (productAffineCover hP' U' V').I₀)
      (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens (productAffineCover hP' U' V') (ρ' k)),
      refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
          (crossCupH1 hπ' hP' U' V' (TensorProduct.map fX₁ fY₁ t)) =
        -refinementH2 πP' (productAffineCover hP' U' V') V₁' ρ' hρ'
          (crossCupH1 hπ' hP' U' V' (TensorProduct.comm R _ _ (TensorProduct.map gX gY t))) := by
  obtain ⟨V₁, hV₁, ρ, hρ, e, hce⟩ := ht
  let r := quotientReductionMap πP I
  let r' := quotientReductionMap πP' I
  have hm₁ : (n₁ ≫ r) ≫ πP = r' ≫ πP' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hn₁, ← pullback.condition]
  have hm₂ : (n₂ ≫ r) ≫ πP = r' ≫ πP' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hn₂, ← pullback.condition]
  obtain ⟨E₁⟩ := nonempty_reducedChartRefinement πP' I hI (n₁ ≫ r)
    (productAffineCover hP' U' V') V₁
  obtain ⟨E₂⟩ := nonempty_reducedChartRefinement πP' I hI (n₂ ≫ r) E₁.cover V₁
  let σ : E₂.cover.I₀ → (productAffineCover hP' U' V').I₀ := E₁.sourceIndex ∘ E₂.sourceIndex
  have hσ : ∀ k, coverOpens E₂.cover k ≤ coverOpens (productAffineCover hP' U' V') (σ k) :=
    fun k => (E₂.sourceLE k).trans (E₁.sourceLE (E₂.sourceIndex k))
  let γ₁ : E₂.cover.I₀ → V₁.I₀ := E₁.targetIndex ∘ E₂.sourceIndex
  have hγ₁ : ∀ k, r' ⁻¹ᵁ coverOpens E₂.cover k ≤ (n₁ ≫ r) ⁻¹ᵁ coverOpens V₁ (γ₁ k) :=
    fun k => (r'.preimage_mono (E₂.sourceLE k)).trans (E₁.targetLE (E₂.sourceIndex k))
  refine ⟨E₂.cover, inferInstance, σ, hσ, ?_⟩
  let L₁ := localPullbacksOfReduction πP' I hI (n₁ ≫ r) hm₁ γ₁ hγ₁
  let L₂ := localPullbacksOfReduction πP' I hI (n₂ ≫ r) hm₂ E₂.targetIndex E₂.targetLE
  apply h2ToDegreeTwoQuotient_injective πP' E₂.cover
  rw [map_neg, crossCupH1_refinement_corrected I hI hπ hP hπ' hP' U V U' V' V₁ ρ hρ E₂.cover σ hσ L₁
      fX₁ fY₁ (hX₁ V₁ ρ hρ E₂.cover σ hσ γ₁ hγ₁) (hY₁ V₁ ρ hρ E₂.cover σ hσ γ₁ hγ₁) t,
    crossCupH1_refinement_corrected_swap I hI hπ hP hπ' hP' U V U' V' V₁ ρ hρ E₂.cover σ hσ L₂
      gX gY (hX₂ V₁ ρ hρ E₂.cover σ hσ E₂.targetIndex E₂.targetLE)
      (hY₂ V₁ ρ hρ E₂.cover σ hσ E₂.targetIndex E₂.targetLE) t, neg_neg, hce]
  change L₁.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁ ((boundariesTwo πP V₁).mkQ
      ⟨firstChernCocycle πP V₁ LP e, firstChernCocycle_mem_cocyclesTwo πP V₁ LP e⟩)) =
    L₂.degreeTwoQuotientPullback hI (h2ToDegreeTwoQuotient πP V₁ ((boundariesTwo πP V₁).mkQ
      ⟨firstChernCocycle πP V₁ LP e, firstChernCocycle_mem_cocyclesTwo πP V₁ LP e⟩))
  rw [h2ToDegreeTwoQuotient_class]
  exact degreeTwoQuotientPullback_firstChern_eq_of_pullbackIso I hI (n₁ ≫ r) (n₂ ≫ r) hm₁ hm₂
    γ₁ E₂.targetIndex hγ₁ E₂.targetLE α e

end Langlands.AlgebraicGeometry.AffineCechDeRham
