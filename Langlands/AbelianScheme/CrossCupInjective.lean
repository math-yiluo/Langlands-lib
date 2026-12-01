import Langlands.AbelianScheme.ArtinianDeRhamTensorInversion
import Langlands.AbelianScheme.ArtinianDeRhamRefinement
import Langlands.AbelianScheme.ArtinianHodgeInversionCover
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupNaturality
import Langlands.Cohomology.Bicosimplicial.AlexanderWhitneyLowDegree

/-! # Injectivity of the cross cup product for two abelian schemes -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open HomologicalComplex
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Cohomology.ModuleComplex
open Langlands.Algebra

section Generic

variable {R : Type u} [CommRing R]

/-- Rewriting the argument of a module map by an equation of elements. -/
lemma moduleMap_apply_eq_of_eq {M N : ModuleCat.{u} R} (Ψ : M ⟶ N) (a b : M) (hab : a = b)
    (c : N) (h : Ψ b = c) : Ψ a = c :=
  hab ▸ h

/-- A linear map out of a tensor product that agrees on pure tensors with an
isomorphism onto a submodule followed by the inclusion and a second
isomorphism agrees with that composite everywhere and is injective. -/
lemma eq_and_injective_of_tmul_eq' {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {T Q : ModuleCat.{u} R} {S : Submodule R T}
    (I : ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R S) (J : T ≅ Q)
    (κ : M ⊗[R] N →ₗ[R] Q) (h : ∀ x y, J.hom (I.hom (x ⊗ₜ[R] y)).val = κ (x ⊗ₜ[R] y)) :
    (∀ t, J.hom (I.hom t).val = κ t) ∧ Function.Injective κ := by
  let g : M ⊗[R] N →ₗ[R] Q := J.hom.hom ∘ₗ S.subtype ∘ₗ I.hom.hom
  have hg : g = κ := TensorProduct.ext' h
  have hinj : Function.Injective g :=
    ((ModuleCat.mono_iff_injective J.hom).1 inferInstance).comp
      (S.injective_subtype.comp ((ModuleCat.mono_iff_injective I.hom).1 inferInstance))
  exact ⟨fun t => LinearMap.congr_fun hg t, hg ▸ hinj⟩

end Generic

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (A B : AbelianScheme (Spec (CommRingCat.of R)))

local notation "hP" => abelianProductIsPullback A B
set_option quotPrecheck false in
local notation "πPr" => (A.X ⊗ B.X).hom
set_option quotPrecheck false in
local notation "hAW" => Langlands.Cohomology.Bicosimplicial.alexanderWhitneyLowDegreeQuasiIso

omit [IsArtinianRing R] [Algebra ℚ R] in
/-- The relative differentials of the product have a finite global frame. -/
lemma exists_abelianProductFrame : ∃ n : Type u, Finite n ∧ Nonempty
    (SheafOfModules.free (R := (A.X ⊗ B.X).left.ringCatSheaf) n ≅
      Langlands.Scheme.relativeDifferentials (πPr)) :=
  exists_finiteFreeRelativeDifferentials (prod A B)

section Involutive

variable (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (α : U.I₀ → U.I₀) (hα : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (α i))
  (β : V.I₀ → V.I₀) (hβ : ∀ i, coverOpens V i ≤ ι[B.X].left ⁻¹ᵁ coverOpens V (β i))
  (ha : Function.Involutive α) (hb : Function.Involutive β)

set_option quotPrecheck false in
local notation "ψ" => productTensorH2Iso (πP := πPr) rfl (hP) U V (hAW)
set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- On pure tensors, the negative-part isomorphism followed by the product
comparison is the cross cup product. -/
theorem productTensorH2Iso_negativeInversions_tmul (x : H1 A.X.hom U) (y : H1 B.X.hom V) :
    (ψ).hom ((deRhamH1TensorIso_negativeInversions A B U V α hα β hβ ha hb).hom
        (x ⊗ₜ[R] y)).val = κ (x ⊗ₜ[R] y) := by
  obtain ⟨X, Y, rfl, rfl, h⟩ :=
    deRhamH1TensorIso_negativeInversions_tmul A B U V α hα β hβ ha hb x y
  exact moduleMap_apply_eq_of_eq (ψ).hom _ _ h _
    (productTensorH2Iso_tensorDegreeOneCycles_crossCup (πP := πPr) rfl (hP) U V (hAW) X Y)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The cross cup product is the negative-part isomorphism followed by the
inclusion and the product comparison, and it is injective. -/
theorem crossCupH1_eq_negativeInversions_and_injective :
    (∀ t, (ψ).hom ((deRhamH1TensorIso_negativeInversions A B U V α hα β hβ ha hb).hom t).val =
      κ t) ∧ Function.Injective κ :=
  eq_and_injective_of_tmul_eq' (deRhamH1TensorIso_negativeInversions A B U V α hα β hβ ha hb)
    (ψ) κ (productTensorH2Iso_negativeInversions_tmul A B U V α hα β hβ ha hb)

end Involutive

variable (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V

set_option maxHeartbeats 1000000 in
/-- The cross cup product of first de Rham classes of two abelian schemes is
injective on arbitrary finite affine covers. -/
theorem crossCupH1_injective_abelian : Function.Injective (κ) := by
  obtain ⟨n, hn, ⟨E⟩⟩ := exists_abelianProductFrame A B
  let U₀ := inversionCover A U
  let V₀ := inversionCover B V
  have hU := deRhamRefinement_bijective A U U₀ (inversionOriginalChart A U)
    (inversionOriginalChart_le A U)
  have hV := deRhamRefinement_bijective B V V₀ (inversionOriginalChart B V)
    (inversionOriginalChart_le B V)
  have hinj₀ := (crossCupH1_eq_negativeInversions_and_injective A B U₀ V₀
    (swapChart U ι[A.X].left) (doubledCover_le_preimage U ι[A.X].left (inversion_left_sq A))
    (swapChart V ι[B.X].left) (doubledCover_le_preimage V ι[B.X].left (inversion_left_sq B))
    (swapChart_swapChart U ι[A.X].left) (swapChart_swapChart V ι[B.X].left)).2
  have href := (refinementH2_bijective (πPr) (productAffineCover (hP) U₀ V₀)
    (productAffineCover (hP) U V)
    (Prod.map (inversionOriginalChart A U) (inversionOriginalChart B V))
    (productAffineCover_refine (hP) U₀ V₀ U V (inversionOriginalChart A U) (fun _ => le_rfl)
      (inversionOriginalChart B V) (fun _ => le_rfl)) E).1
  intro s₁ s₂ hs
  obtain ⟨t₁, rfl⟩ := TensorProduct.map_surjective hU.2 hV.2 s₁
  obtain ⟨t₂, rfl⟩ := TensorProduct.map_surjective hU.2 hV.2 s₂
  have k₁ := refinementH2_crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ U V
    (inversionOriginalChart A U) (fun _ => le_rfl) (inversionOriginalChart B V)
    (fun _ => le_rfl) t₁
  have k₂ := refinementH2_crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ U V
    (inversionOriginalChart A U) (fun _ => le_rfl) (inversionOriginalChart B V)
    (fun _ => le_rfl) t₂
  have h₂ := k₁.trans (hs.trans k₂.symm)
  have h₃ : crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ t₁ = crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ t₂ :=
    href h₂
  have ht : t₁ = t₂ := hinj₀ h₃
  rw [ht]

/-- At most one tensor of first de Rham classes has a cross cup product
refining to the first Chern class of a given line bundle on the product. -/
theorem crossCupH1_firstChern_unique (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (s₁ s₂ : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (h₁ : RefinesToFirstChern (πPr) (productAffineCover (hP) U V) L (κ s₁))
    (h₂ : RefinesToFirstChern (πPr) (productAffineCover (hP) U V) L (κ s₂)) : s₁ = s₂ := by
  obtain ⟨n, hn, ⟨E⟩⟩ := exists_abelianProductFrame A B
  exact crossCupH1_injective_abelian A B U V (RefinesToFirstChern.unique _ E _ _ h₁ h₂)

end Langlands.AbelianScheme
