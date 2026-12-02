import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicStatement
import Langlands.Cohomology.EtaleFiniteness.ModuleLiftInverseImage
import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof
import Langlands.Geometry.EtaleRestrictionSectionComparison
import WeilConjectures.AlgebraicGeometry.Sites.CohomologyContinuity
import WeilConjectures.SixFunctors.ProEtale.GaloisAcyclic.FieldExtension

/-!
# Injective sheaves become acyclic on a separable algebraic base change: proof

The projection from each finite subextension is étale, so its inverse image preserves
injectives. The module-to-abelian comparison transports the resulting cohomology vanishing
to the abelian sheaves used by étale cohomology continuity. Continuity gives vanishing at
the inverse limit, and the same comparison identifies it with vanishing for the module sheaf.
-/

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

section Transfer

variable (R : Type u) [CommRing R]

/-- On a quasi-compact quasi-separated scheme `Y`, the module cohomology of `T` vanishes
in degree `q` exactly when the abelian cohomology of a sheaf isomorphic to
`moduleLiftSheaf T` vanishes in that degree. -/
theorem isZero_cohomology_iff_isZero_rightDerived {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (T : ModuleSheaf Y R)
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (e : G ≅ moduleLiftSheaf T) (q : ℕ) :
    IsZero ((cohomology Y R q).obj T) ↔
      IsZero (((Etale.sectionsFunctor AddCommGrpCat.{u + 1} Y).rightDerived q).obj G) := by
  obtain ⟨φ⟩ := etaleModuleAbelianCohomology Y R T G ⟨(sheafToPresheaf _ _).mapIso e⟩ q
  refine ModuleCat.isZero_iff_subsingleton.trans (Iff.trans ?_
    (Sheaf.subsingleton_H_iff_isZero_rightDerived Y.smallEtaleTopology
      (Scheme.isTerminalEtaleMkId Y) q G))
  exact φ.toEquiv.subsingleton_congr

/-- For an étale morphism `g : Y ⟶ X` from a quasi-compact quasi-separated scheme and an
injective sheaf `I` of `R`-modules on `X`, the abelian sheaf `g^* I` (values lifted to
`AddCommGrpCat.{u + 1}`) has no cohomology in positive degrees. -/
theorem isZero_rightDerived_upperStar_moduleLiftSheaf_of_etale {X Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (g : Y ⟶ X) [Etale g] (I : ModuleSheaf X R)
    [Injective I] (q : ℕ) :
    IsZero (((Etale.sectionsFunctor AddCommGrpCat.{u + 1} Y).rightDerived (q + 1)).obj
      ((Etale.upperStar AddCommGrpCat.{u + 1} g).obj (moduleLiftSheaf I))) := by
  refine (isZero_cohomology_iff_isZero_rightDerived R ((inverseImage g R).obj I) _
    (moduleLiftInverseImageIso g I).symm (q + 1)).1 ?_
  exact Functor.isZero_rightDerived_obj_injective_succ _ q _

end Transfer

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]

/-- For a separable algebraic extension `L / K` and a quasi-compact quasi-separated
`X ⟶ Spec K`, the inverse image of an injective sheaf of `R`-modules on `X` has vanishing
positive-degree étale cohomology on `X_L`. -/
theorem baseChangeInjectiveAcyclic [Algebra.IsSeparable K L] [QuasiCompact f]
    [QuasiSeparated f] : BaseChangeInjectiveAcyclicStatement (L := L) f R := by
  intro I hI q
  have : Algebra.IsAlgebraic K L := inferInstance
  -- The schemes `X_E` over `X` form a cofiltered system with limit `X_L`.
  let D := FiniteIntermediateField.overDiagram K L ⋙ Over.pullback f
  let c₀ := (Over.pullback f).mapCone (FiniteIntermediateField.overCone K L)
  have hc₀ : IsLimit ((Over.forget X).mapCone c₀) :=
    isLimitOfPreserves (Over.forget X)
      (isLimitOfPreserves (Over.pullback f) (FiniteIntermediateField.isLimitOverCone K L))
  let iso : c₀.pt ≅ Over.mk (geometricProjection (L := L) f) :=
    Over.isoMk (pullbackSymmetry _ _) (pullbackSymmetry_hom_comp_fst _ _)
  have hc : IsLimit ((Over.forget X).mapCone (c₀.extend iso.inv)) :=
    hc₀.ofIsoLimit ((Cone.functoriality _ (Over.forget X)).mapIso (Cone.extendIso c₀ iso))
  -- Each level is quasi-compact and quasi-separated, with affine transition maps.
  have hlevel (E : (FiniteIntermediateField K L)ᵒᵖ) :
      Etale (D.obj E).hom ∧ IsAffineHom (D.obj E).hom ∧ CompactSpace (D.obj E).left ∧
        QuasiSeparatedSpace (D.obj E).left := by
    obtain ⟨⟨E, hE⟩⟩ := E
    let a := Spec.map (CommRingCat.ofHom (algebraMap K E))
    have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
    have : Algebra.Etale K E :=
      ⟨Algebra.FormallyEtale.of_isSeparable K E,
        Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    have ha : Etale a := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr inferInstance
    have : QuasiCompact (pullback.fst a f) := MorphismProperty.pullback_fst _ _ inferInstance
    have : QuasiSeparated (pullback.fst a f) := MorphismProperty.pullback_fst _ _ inferInstance
    refine ⟨MorphismProperty.pullback_snd _ _ ha,
      MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine a),
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst a f),
      quasiSeparatedSpace_of_quasiSeparated (pullback.fst a f)⟩
  have (E : (FiniteIntermediateField K L)ᵒᵖ) : CompactSpace (D.obj E).left := (hlevel E).2.2.1
  have (E : (FiniteIntermediateField K L)ᵒᵖ) : QuasiSeparatedSpace (D.obj E).left :=
    (hlevel E).2.2.2
  have {E E' : (FiniteIntermediateField K L)ᵒᵖ} (g : E ⟶ E') : IsAffineHom (D.map g).left := by
    have := (hlevel E).2.1
    have := (hlevel E').2.1
    have : IsAffineHom ((D.map g).left ≫ (D.obj E').hom) := by
      rw [Over.w (D.map g)]
      infer_instance
    exact IsAffineHom.of_comp _ (D.obj E').hom
  -- The limit `X_L` is also quasi-compact and quasi-separated.
  let b := Spec.algebraMap K L
  have : QuasiCompact (pullback.snd f b) := MorphismProperty.pullback_snd _ _ inferInstance
  have : QuasiSeparated (pullback.snd f b) := MorphismProperty.pullback_snd _ _ inferInstance
  have : CompactSpace (geometricScheme (L := L) f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f b)
  have : QuasiSeparatedSpace (geometricScheme (L := L) f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f b)
  refine (isZero_cohomology_iff_isZero_rightDerived R _ _
    (moduleLiftInverseImageIso (geometricProjection (L := L) f) I).symm
      (q + 1)).2 ?_
  exact Etale.isZero_rightDerived_sectionsFunctor_upperStar_of_isLimit_addCommGrpCat
    (moduleLiftSheaf I) D (c₀.extend iso.inv) hc (q + 1) fun E ↦
      have := (hlevel E).1
      isZero_rightDerived_upperStar_moduleLiftSheaf_of_etale R (D.obj E).hom I q

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
