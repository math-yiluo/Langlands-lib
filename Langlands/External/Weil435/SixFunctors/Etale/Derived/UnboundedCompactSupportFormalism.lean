-- Adapted for Lean 4.35.0 from formal-arithmetic-geometry/weil-conjectures@87f502c3c4df317abcd36def111a6a5e41bb1cd3 (WeilConjectures.SixFunctors.Etale.Derived.UnboundedCompactSupportFormalism).
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement
public import WeilConjectures.SixFunctors.Etale.Derived.CompactificationRefinementLowerStar
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionProper
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.Canonical
public import Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible
public import Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
import all WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement
import all Langlands.External.Weil435.SixFunctors.Etale.Derived.LowerShriekIterateFrobeniusFormalism

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000


/-!
# The compact support formalism of the unbounded étale derived categories

The unbounded derived categories `D(X_ét, Λ)` of étale sheaves of `Λ`-modules, with the functors
`D(f^*)` induced by the exact pullbacks, the derived pushforwards `Rf_*` and the extensions by zero
`D(j_!)` along open immersions, form a compact support formalism
(`AlgebraicGeometry.Etale.unboundedCompactSupportFormalism`). For a finite coefficient ring it
satisfies proper base change, and its comparison and composition isomorphisms of the compactly
supported direct images are those of the unbounded derived lower shriek:

* `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism_refinementComparison`: the comparison
  along a refinement is
  `AlgebraicGeometry.Etale.rightDerivedLowerShriekOfCompactificationComparison`;
* `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism_shriekIso`: the comparison of two
  compactifications is `AlgebraicGeometry.Etale.rightDerivedLowerShriekOfCompactificationIso`;
* `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism_lowerShriekCompIso`: the composition
  isomorphism is `AlgebraicGeometry.Etale.unboundedEtaleLowerShriekCompIso`.

The formalism and these identifications are those of the private formalism of
`WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement`,
made available here with the standard category structures on the derived categories.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (A : Type (u + 1)) [CommRing A]

section Coherence

variable {X Y Z W : Scheme.{u}}

/-- Associativity of the composition isomorphisms `D((f ≫ g)^*) ≅ D(g^*) ⋙ D(f^*)`. -/
theorem unboundedEtaleUpperStarCompIso_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (M : DerivedCategoryModule A W) :
    (unboundedEtaleUpperStarCompIso A (f ≫ g) h).hom.app M ≫
        (unboundedEtaleUpperStarCompIso A f g).hom.app
          ((upperStar (ModuleCat.{u + 1} A) h).mapDerivedCategory.obj M) =
      eqToHom (by rw [Category.assoc]) ≫ (unboundedEtaleUpperStarCompIso A f (g ≫ h)).hom.app M ≫
        (upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategory.map
          ((unboundedEtaleUpperStarCompIso A g h).hom.app M) :=
  (unboundedFormalism A).pbComp_assoc f g h M

/-- The left unit law of the composition isomorphisms of `D(f^*)`. -/
theorem unboundedEtaleUpperStarCompIso_id_left (f : X ⟶ Y) (M : DerivedCategoryModule A Y) :
    (unboundedEtaleUpperStarCompIso A (𝟙 X) f).hom.app M ≫
        (unboundedEtaleUpperStarIdIso A X).hom.app
          ((upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategory.obj M) =
      eqToHom (by simp) :=
  (unboundedFormalism A).pbId_comp f M

/-- The right unit law of the composition isomorphisms of `D(f^*)`. -/
theorem unboundedEtaleUpperStarCompIso_id_right (f : X ⟶ Y) (M : DerivedCategoryModule A Y) :
    (unboundedEtaleUpperStarCompIso A f (𝟙 Y)).hom.app M ≫
        (upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategory.map
          ((unboundedEtaleUpperStarIdIso A Y).hom.app M) =
      eqToHom (by simp) :=
  (unboundedFormalism A).pbComp_id f M

end Coherence

/-- **The compact support formalism of the unbounded étale derived categories**: the derived
categories `D(X_ét, Λ)`, the functors `D(f^*)` induced by the exact pullbacks with their
composition and identity isomorphisms, the derived pushforwards `Rf_*` and the extensions by zero
`D(j_!)` along open immersions. -/
noncomputable abbrev unboundedCompactSupportFormalism : CompactSupportFormalism where
  obj X := DerivedCategoryModule A X
  pb f := (upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategory
  pbId X := unboundedEtaleUpperStarIdIso A X
  pbComp f g := unboundedEtaleUpperStarCompIso A f g
  pbComp_assoc := unboundedEtaleUpperStarCompIso_assoc A
  pbId_comp := unboundedEtaleUpperStarCompIso_id_left A
  pbComp_id := unboundedEtaleUpperStarCompIso_id_right A
  pf f := (lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor
  adj f := mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f
  sh j hj := haveI := hj.out; (openImmersionLowerShriek (ModuleCat.{u + 1} A) j).mapDerivedCategory
  shAdj j hj := haveI := hj.out; (openImmersionLowerShriekUpperStarAdjunction
    (ModuleCat.{u + 1} A) j).mapDerivedCategoryAdjunction

/-- Base change for the extension by zero holds in the unbounded étale formalism. -/
instance hasBaseChange_unboundedCompactSupportFormalism :
    (unboundedCompactSupportFormalism A).HasBaseChange :=
  unbounded_has_base_change A

/-- Proper base change holds in the unbounded étale formalism, for finite coefficients. -/
instance hasProperExchange_unboundedCompactSupportFormalism [Finite A] :
    (unboundedCompactSupportFormalism A).HasProperExchange :=
  unbounded_has_proper_exchange A

variable {X Y Z : Scheme.{u}}

/-- The composition isomorphism of the pushforwards of the unbounded étale formalism is the
inverse of the composition isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. -/
lemma unboundedCompactSupportFormalism_pfComp' (f : X ⟶ Y) (g : Y ⟶ Z) :
    (unboundedCompactSupportFormalism A).pfComp' f g (f ≫ g) rfl =
      (rightDerivedLowerStarComp (ModuleCat.{u + 1} A) f g).symm :=
  unbounded_pf_comp A f g

/-- The comparison along a refinement of the unbounded étale formalism is the comparison
`rightDerivedLowerShriekOfCompactificationComparison` of the unbounded derived lower shrieks. -/
lemma unboundedCompactSupportFormalism_refinementComparison {f : X ⟶ Y}
    {c d : Compactification f} (r : c.Refinement d) (hr : IsPullback c.i (𝟙 X) r.hom d.i) :
    (unboundedCompactSupportFormalism A).refinementComparison r hr =
      rightDerivedLowerShriekOfCompactificationComparison (ModuleCat.{u + 1} A) r hr :=
  unbounded_refinement_comparison A r hr

/-- The comparison of two compactifications in the unbounded étale formalism is the comparison
`rightDerivedLowerShriekOfCompactificationIso` of the unbounded derived lower shrieks. -/
lemma unboundedCompactSupportFormalism_shriekIso [Finite A] {f : X ⟶ Y} [QuasiCompact f]
    (c d : Compactification f) :
    (unboundedCompactSupportFormalism A).shriekIso c d =
      rightDerivedLowerShriekOfCompactificationIso A c d :=
  unbounded_shriek_iso A c d

/-- The composition isomorphism of the unbounded étale formalism is the composition isomorphism
`unboundedEtaleLowerShriekCompIso` of the unbounded derived lower shrieks. -/
lemma unboundedCompactSupportFormalism_lowerShriekCompIso [Finite A] (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
    [QuasiCompact f] [QuasiCompact (f ≫ g)] :
    (unboundedCompactSupportFormalism A).lowerShriekCompIso f g =
      unboundedEtaleLowerShriekCompIso A f g :=
  unbounded_chosen_comp A f g

/-- The forget-supports map of the trivial compactification of a proper `g` is the identity
`(𝟙)_! ≅ 𝟭` of the unbounded étale formalism. -/
lemma compactificationForgetSupports_ofIsProper_eq (g : X ⟶ Y) [IsProper g] :
    compactificationForgetSupports (ModuleCat.{u + 1} A) (Compactification.ofIsProper g) =
      Functor.whiskerRight ((unboundedCompactSupportFormalism A).shId X).hom
          ((unboundedCompactSupportFormalism A).pf g) ≫
        (Functor.leftUnitor _).hom :=
  compactificationForgetSupports_ofIsProper A g

/-- **The composition isomorphism of the unbounded `Rf_!` through a triangle of
compactifications**: for `f ≫ g = h`, any triangle of compactifications `T` of `f` and `g` and any
compactification `c` of `h`, the composition isomorphism `Rh_! ≅ Rf_! ⋙ Rg_!` is the comparison
with `c`, the comparison of `c` with `T.cfg`, the inverse of the composition isomorphism of `T` and
the comparisons of `T.cf` and `T.cg` with the chosen compactifications, in the compact support
formalism `unboundedCompactSupportFormalism`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_hom_eq_compIso [Finite A] (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (w : f ≫ g = h) [HasCompactification f] [HasCompactification g]
    [HasCompactification h] [QuasiCompact f] [QuasiCompact g] [QuasiCompact h]
    (T : Compactification.Triangle f g) (c : Compactification h) :
    (rightDerivedLowerShriekCompIsoOfEq A f g h w).hom =
      ((unboundedCompactSupportFormalism A).shriekIso c
          (HasCompactification.compactification h)).inv ≫
        ((unboundedCompactSupportFormalism A).shriekIso c (T.cfg.copy w.symm)).hom ≫
        ((unboundedCompactSupportFormalism A).compIso T).inv ≫
        (NatIso.hcomp ((unboundedCompactSupportFormalism A).shriekIso T.cf
            (HasCompactification.compactification f))
          ((unboundedCompactSupportFormalism A).shriekIso T.cg
            (HasCompactification.compactification g))).hom := by
  subst w
  have h₁ : (rightDerivedLowerShriekCompIsoOfEq A f g (f ≫ g) rfl).hom =
      ((unboundedCompactSupportFormalism A).lowerShriekCompIso f g).inv := by
    rw [rightDerivedLowerShriekCompIsoOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
      Category.id_comp]
    exact (congrArg Iso.hom (CompactificationComparison.rightDerivedLowerShriekCompIso_eq_symm f g)).trans
      (congrArg Iso.inv (unboundedCompactSupportFormalism_lowerShriekCompIso A f g).symm)
  have h₂ : (unboundedCompactSupportFormalism A).lowerShriekCompIso f g =
      NatIso.hcomp ((unboundedCompactSupportFormalism A).shriekIso
          (HasCompactification.compactification f) T.cf)
        ((unboundedCompactSupportFormalism A).shriekIso
          (HasCompactification.compactification g) T.cg) ≪≫
      (unboundedCompactSupportFormalism A).compIso T ≪≫
      (unboundedCompactSupportFormalism A).shriekIso T.cfg
        (HasCompactification.compactification (f ≫ g)) :=
    Iso.ext ((unboundedCompactSupportFormalism A).lowerShriekCompIso_hom_eq T)
  rw [h₁, h₂]
  simp only [Iso.trans_inv, Category.assoc]
  rw [← (unboundedCompactSupportFormalism A).shriekIso_trans c T.cfg
      (HasCompactification.compactification (f ≫ g)),
    ← (unboundedCompactSupportFormalism A).shriekIso_symm T.cf,
    ← (unboundedCompactSupportFormalism A).shriekIso_symm T.cg]
  ext N
  simp [Compactification.copy]

/-- **The identification `Rf_! ≅ Rf_*` of a proper `f` in the unbounded étale formalism**: for any
compactification `c` of `f`, it is the comparison of the chosen compactification with `c` and with
the trivial compactification `X ⟶[𝟙] X ⟶[f] Y`, followed by `(𝟙 X)_! ≅ 𝟭`. -/
lemma rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_shriekIso [Finite A] (f : X ⟶ Y)
    [IsProper f] [HasCompactification f] [QuasiCompact f] (c : Compactification f) :
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} A) f).hom =
      ((unboundedCompactSupportFormalism A).shriekIso c
          (HasCompactification.compactification f)).inv ≫
        ((unboundedCompactSupportFormalism A).shriekIso c (Compactification.ofIsProper f)).hom ≫
        Functor.whiskerRight ((unboundedCompactSupportFormalism A).shId X).hom
          ((unboundedCompactSupportFormalism A).pf f) ≫ (Functor.leftUnitor _).hom := by
  have hFS : (rightDerivedLowerShriekOfCompactificationIso A
      (HasCompactification.compactification f) (Compactification.ofIsProper f)).hom ≫
      compactificationForgetSupports (ModuleCat.{u + 1} A) (Compactification.ofIsProper f) =
      compactificationForgetSupports (ModuleCat.{u + 1} A)
        (HasCompactification.compactification f) := by
    ext M
    exact rightDerivedLowerShriekOfCompactificationIso_hom_app_comp_toLowerStar _ _ _ M
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_compactificationForgetSupports,
    ← hFS, compactificationForgetSupports_ofIsProper_eq,
    ← unboundedCompactSupportFormalism_shriekIso,
    ← (unboundedCompactSupportFormalism A).shriekIso_trans (HasCompactification.compactification f)
      c (Compactification.ofIsProper f),
    ← (unboundedCompactSupportFormalism A).shriekIso_symm c]
  simp

end AlgebraicGeometry.Etale
