import Langlands.Sheaf.Equivariant.AnalyticEtaleDerivedProperRestriction
import Langlands.Sheaf.Equivariant.AnalyticEtaleProperRestrictionLaws
import Langlands.Cohomology.DerivedPlusExactSourceNaturality
import Langlands.Geometry.Analytic.EtaleSiteRestrictionCoherence

/-! # Functoriality of proper pullback of compactly supported analytic étale complexes -/

noncomputable section

universe u v uL w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Cohomology.DerivedPlusExactSource

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y Z : LocalizedCategory.{u, v, v} (K := K)}
  {f : X ⟶ Y} {g : Y ⟶ Z} (hf : etale f) (hg : etale g)
  (R : Type (max u (v + 1) uL)) [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) uL} R)]

private abbrev identityEtale (X : LocalizedCategory.{u, v, v} (K := K)) : etale (𝟙 X) :=
  etale_of_isIso (𝟙 X)

variable (Lₓ : Type uL) [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj X)]
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjX : Function.Surjective (pointProjection Lₓ X))

/-- After the sheaf restriction identification, derived compact pullback along the identity
is the identity. -/
theorem etaleCompactComplexRestriction_id (hp : IsProperMap (localizedSpaceFunctor.map (𝟙 X))) :
    etaleCompactComplexRestriction (identityEtale X) R Lₓ Lₓ hX hX surjX surjX hp ≫
        Functor.whiskerRight (etaleRestrictionId.{u, v, uL} R X).hom
          (etaleCompactComplex Lₓ hX R) =
      𝟙 (etaleCompactComplex Lₓ hX R) := by
  let := etale_hasSheafify.{u, v, uL} X R
  let := etale_enoughInjectives.{u, v, uL} X R
  let := HasDerivedCategory.standard
    (Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R))
  let T := etaleRestriction.{u, v, uL} (identityEtale X) R
  let F := etaleCompactSections Lₓ hX R
  let τ := etaleCompactSectionsRestriction.{u, v, uL} (identityEtale X) R Lₓ Lₓ
    hX hX surjX surjX hp
  let ρ := (etaleRestrictionId.{u, v, uL} R X).hom
  have hs : τ ≫ Functor.whiskerRight ρ F = (Functor.leftUnitor F).inv := by
    apply NatTrans.ext
    funext A
    exact etaleCompactSectionsRestriction_id.{u, v, uL} R Lₓ hX surjX hp A
  change derivedComplexComparison T F F τ ≫
      Functor.whiskerRight ρ (Langlands.Cohomology.DerivedPlus.derivedComplex F) =
    (Functor.leftUnitor (Langlands.Cohomology.DerivedPlus.derivedComplex F)).inv
  rw [derivedComplexComparison_whiskerRight, hs, derivedComplexComparison_id]

variable (Lᵧ L𝓏 : Type uL) [NormedField Lᵧ] [NormedAlgebra K Lᵧ]
  [NormedField L𝓏] [NormedAlgebra K L𝓏]
  [T2Space (localizedSpaceFunctor.obj Y)] [T2Space (localizedSpaceFunctor.obj Z)]
  (hY : ∀ y : (localizedFieldPointFunctor Lᵧ).obj Y, EtaleSite.PointAxioms Lᵧ y)
  (hZ : ∀ z : (localizedFieldPointFunctor L𝓏).obj Z, EtaleSite.PointAxioms L𝓏 z)
  (surjY : Function.Surjective (pointProjection Lᵧ Y))
  (surjZ : Function.Surjective (pointProjection L𝓏 Z))

/-- Successive proper pullbacks of compactly supported complexes agree with pullback along
the composite, after the canonical comparison of the sheaf restrictions. -/
theorem etaleCompactComplexRestriction_comp
    (hp : IsProperMap (localizedSpaceFunctor.map f))
    (hq : IsProperMap (localizedSpaceFunctor.map g))
    (hcomp : IsProperMap (localizedSpaceFunctor.map (f ≫ g))) :
    etaleCompactComplexRestriction hg R Lᵧ L𝓏 hY hZ surjY surjZ hq ≫
      Functor.whiskerLeft (etaleRestriction.{u, v, uL} hg R)
        (etaleCompactComplexRestriction hf R Lₓ Lᵧ hX hY surjX surjY hp) ≫
      Functor.whiskerRight (etaleRestrictionComp.{u, v, uL} hf hg R).hom
        (etaleCompactComplex Lₓ hX R) =
    etaleCompactComplexRestriction (etale_comp hf hg) R Lₓ L𝓏 hX hZ surjX surjZ hcomp := by
  let := etale_hasSheafify.{u, v, uL} X R
  let := etale_hasSheafify.{u, v, uL} Y R
  let := etale_hasSheafify.{u, v, uL} Z R
  let := etale_enoughInjectives.{u, v, uL} X R
  let := etale_enoughInjectives.{u, v, uL} Y R
  let := etale_enoughInjectives.{u, v, uL} Z R
  let := HasDerivedCategory.standard
    (Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R))
  let := HasDerivedCategory.standard
    (Sheaf (etaleTopology Y) (ModuleCat.{max u (v + 1) uL} R))
  let := HasDerivedCategory.standard
    (Sheaf (etaleTopology Z) (ModuleCat.{max u (v + 1) uL} R))
  let T := etaleRestriction.{u, v, uL} hg R
  let S := etaleRestriction.{u, v, uL} hf R
  let U := etaleRestriction.{u, v, uL} (etale_comp hf hg) R
  let F := etaleCompactSections L𝓏 hZ R
  let G := etaleCompactSections Lᵧ hY R
  let H := etaleCompactSections Lₓ hX R
  let α := etaleCompactSectionsRestriction.{u, v, uL} hg R Lᵧ L𝓏 hY hZ surjY surjZ hq
  let β := etaleCompactSectionsRestriction.{u, v, uL} hf R Lₓ Lᵧ hX hY surjX surjY hp
  let γ := etaleCompactSectionsRestriction.{u, v, uL} (etale_comp hf hg) R Lₓ L𝓏
    hX hZ surjX surjZ hcomp
  let ρ := (etaleRestrictionComp.{u, v, uL} hf hg R).hom
  have hs : α ≫ Functor.whiskerLeft T β ≫ Functor.whiskerRight ρ H = γ := by
    apply NatTrans.ext
    funext A
    exact etaleCompactSectionsRestriction_comp.{u, v, uL}
      hf hg R Lₓ hX surjX Lᵧ L𝓏 hY hZ surjY surjZ hp hq hcomp A
  change derivedComplexComparison T F G α ≫
      Functor.whiskerLeft T (derivedComplexComparison S G H β) ≫
      Functor.whiskerRight ρ (Langlands.Cohomology.DerivedPlus.derivedComplex H) =
    derivedComplexComparison U F H γ
  rw [← Category.assoc, derivedComplexComparison_comp,
    derivedComplexComparison_whiskerRight, Category.assoc, hs]

/-- Proper derived restriction along an étale arrow equal to the identity is the
identity under the corresponding sheaf comparison. -/
theorem etaleCompactComplexRestriction_id_of_eq
    {i : X ⟶ X} (hi : etale i) (e : i = 𝟙 X)
    (hp : IsProperMap (localizedSpaceFunctor.map i)) :
    etaleCompactComplexRestriction hi R Lₓ Lₓ hX hX surjX surjX hp ≫
        Functor.whiskerRight
          (EtaleSite.restrictionId (ModuleCat.{max u (v + 1) uL} R) hi e).hom
          (etaleCompactComplex Lₓ hX R) =
      𝟙 (etaleCompactComplex Lₓ hX R) := by
  subst i
  exact etaleCompactComplexRestriction_id R Lₓ hX surjX hp

/-- Proper derived restriction along an étale arrow equal to the composite is the
composite of the proper restrictions under the corresponding sheaf comparison. -/
theorem etaleCompactComplexRestriction_comp_of_eq
    {fg : X ⟶ Z} (hfg : etale fg) (e : fg = f ≫ g)
    (hp : IsProperMap (localizedSpaceFunctor.map f))
    (hq : IsProperMap (localizedSpaceFunctor.map g))
    (hcomp : IsProperMap (localizedSpaceFunctor.map fg)) :
    etaleCompactComplexRestriction hg R Lᵧ L𝓏 hY hZ surjY surjZ hq ≫
      Functor.whiskerLeft (etaleRestriction.{u, v, uL} hg R)
        (etaleCompactComplexRestriction hf R Lₓ Lᵧ hX hY surjX surjY hp) ≫
      Functor.whiskerRight
        (EtaleSite.restrictionComp (ModuleCat.{max u (v + 1) uL} R) hf hg hfg e).hom
        (etaleCompactComplex Lₓ hX R) =
    etaleCompactComplexRestriction hfg R Lₓ L𝓏 hX hZ surjX surjZ hcomp := by
  subst fg
  exact etaleCompactComplexRestriction_comp hf hg R Lₓ hX surjX Lᵧ L𝓏
    hY hZ surjY surjZ hp hq hcomp

end Langlands.Sheaf.Equivariant.Analytic
