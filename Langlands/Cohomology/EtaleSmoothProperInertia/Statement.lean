import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Langlands.Shimura.DecompositionGroupAction
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Inertia acts trivially on the cohomology of a variety with a smooth proper model

Let `F` be a number field, `v` a finite place of `F` and `O_(v) ⊆ F` the valuation ring of `v`.
Let `X` be the generic fibre of a smooth proper scheme `𝒳` over `O_(v)`, and let `M` be the
restriction to `X` of a finite locally constant étale sheaf of modules on `𝒳` killed by an integer
that is a unit at `v`. The absolute Galois group of `F` acts on the étale cohomology of
`X ×_F F̄` with the pulled-back coefficients `M̄` by pullback along the automorphisms of the second
factor, combined with the canonical identification of the pullback of `M̄`. This module states
that every element of the inertia group at `v` acts trivially in every degree. The source is the
smooth specialization of cohomology groups (Milne, *Étale cohomology*, VI, Corollary 4.2, printed
p. 230). See `Statement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

/-- **Smooth and proper good reduction kills inertia.** Let `F` be a number field, `v` a finite
place and `O_(v) = v.valuationSubringAtPrime F`. Let `f : 𝒳 ⟶ Spec O_(v)` be smooth and proper,
with generic fibre `X` (a pullback square `j, s` over `Spec F ⟶ Spec O_(v)`). Let `X̄` with
`π : X̄ ⟶ X` and `s̄ : X̄ ⟶ Spec F̄` be the base change of `X` to `F̄ = AlgebraicClosure F`, and let
`g σ : X̄ ⟶ X̄` (for `σ ∈ Gal(F̄/F)`) fix `π` and lie over `Spec σ`. Let `𝓜` be a finite locally
constant étale sheaf of `R`-modules on `𝒳` killed by `N` with `N ∉ v`, and `M ≅ j⁻¹ 𝓜` on `X`.
Then for every degree `q` and every element `i` of the inertia group of the completion at `v`,
mapped to `Gal(F̄/F)` along Mathlib's chosen closure embedding, the endomorphism of
`H^q(X̄, π⁻¹ M)` given by pullback along `g (i)` followed by the canonical identification
`g(i)⁻¹ π⁻¹ M ≅ (g(i) ≫ π)⁻¹ M = π⁻¹ M` is the identity. -/
def SmoothProperModelInertiaStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)
    {X 𝒳 Xbar : Scheme.{0}} (s : X ⟶ Spec (.of F))
    (f : 𝒳 ⟶ Spec (.of (v.valuationSubringAtPrime F))) (j : X ⟶ 𝒳),
    Smooth f → IsProper f →
    IsPullback j s f
      (Spec.map (CommRingCat.ofHom (algebraMap (v.valuationSubringAtPrime F) F))) →
    ∀ (π : Xbar ⟶ X) (sbar : Xbar ⟶ Spec (.of (AlgebraicClosure F))),
    IsPullback π sbar s (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))) →
    ∀ (g : Field.absoluteGaloisGroup F → (Xbar ⟶ Xbar)) (hgπ : ∀ σ, g σ ≫ π = π),
    (∀ σ : Field.absoluteGaloisGroup F,
      g σ ≫ sbar = sbar ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) →
    ∀ (R : Type) [CommRing R] (𝓜 : ModuleSheaf 𝒳 R) (N : ℕ),
    IsFiniteLocallyConstantEtaleSheaf 𝓜 → N • 𝟙 𝓜 = 0 →
    (N : NumberField.RingOfIntegers F) ∉ v.asIdeal →
    ∀ M : ModuleSheaf X R, Nonempty ((inverseImage j R).obj 𝓜 ≅ M) →
    ∀ [HasDerivedCategory.{wS} (ModuleSheaf Xbar R)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} R)] (q : ℕ) (i : localInertia v),
      cohomologyPullbackWithCoefficients
          (g (localRestriction v
            (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)) i.val))
          R q
          ((inverseImageComp R π _).hom.app M ≫ (inverseImageCongr R (hgπ _)).hom.app M) =
        𝟙 _

end Langlands.Cohomology.EtaleSmoothProperInertia
