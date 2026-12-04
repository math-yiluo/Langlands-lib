import Langlands.AlgebraicGeometry.Picard.PicardLineBundleClasses
import Langlands.AlgebraicGeometry.Picard.RigidifiedClassesEqualizerClosedNoetherianOfSeesawProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import WeilConjectures.AlgebraicGeometry.Picard.RationalPoint

/-! # The neutral relative Picard class of an actual bundle -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AlgebraicGeometry.Picard

/-- Proper flat finitely presented families with geometrically reduced and connected fibres
have the universal structure-sheaf isomorphism used in the Picard exact sequence. -/
theorem isIso_picardPushforwardUnit {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f] (T : Over S) :
    IsIso (pushforwardUnitMap (pullback.snd f T.hom)) := by
  apply isIso_pushforwardUnitMap_of_bijective_app
  intro U _
  exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    (pullback.snd f T.hom) U

/-- A bundle has neutral relative Picard class exactly when it is trivial Zariski
locally over the test scheme, under the universal structure-sheaf condition. -/
theorem picardLineBundleClass_eq_one_iff_locallyIsoOver {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : ∀ T : Over S, IsIso (pushforwardUnitMap (pullback.snd f T.hom)))
    (T : Over S) (L : LineBundle (pullback f T.hom)) :
    picardLineBundleClass f T L = 1 ↔
      Scheme.Modules.LocallyIsoOver (pullback.snd f T.hom) L.obj
        (SheafOfModules.unit (pullback f T.hom).ringCatSheaf) := by
  let g := pullback.snd f T.hom
  constructor
  · intro h
    have hker : L.schemePic ∈ (toPicardFunctorHom f T).ker := h
    rw [← range_pic_mapHom_snd_eq_ker_toPicardFunctorHom f hf T] at hker
    obtain ⟨N, hN⟩ := hker
    let M := (fromSkeleton T.left.Modules).obj N.val
    have e : L.obj ≅ (Scheme.Modules.pullback g).obj M :=
      L.schemePicIso.symm ≪≫
        eqToIso (congrArg (fun P : (pullback f T.hom).Pic =>
          (fromSkeleton _).obj P.val) hN.symm) ≪≫ fromSkeletonToSkeletonIso _
    intro x
    obtain ⟨V, hx, hV⟩ := Scheme.Pic.exists_map_ι_eq_mk_unit N x
    obtain ⟨eV⟩ := Scheme.Pic.nonempty_iso_unit_of_map_eq _ hV
    let j := (g ⁻¹ᵁ V).ι
    exact ⟨V, hx, ⟨(Scheme.Modules.pullback j).mapIso e ≪≫
      (Scheme.Modules.pullbackComp j g).app M ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι g V).symm).app M ≪≫
      ((Scheme.Modules.pullbackComp (g ∣_ V) V.ι).app M).symm ≪≫
      (Scheme.Modules.pullback (g ∣_ V)).mapIso eV ≪≫
      Scheme.Modules.pullbackObjUnitIso (g ∣_ V) ≪≫
      (Scheme.Modules.pullbackObjUnitIso j).symm⟩⟩
  · intro h
    choose V hx hV using h
    let W (x : T.left) : Over S := Over.mk ((V x).ι ≫ T.hom)
    let j (x : T.left) : W x ⟶ T := Over.homMk (V x).ι
    have hR : Sieve.ofArrows W j ∈ Scheme.fppfTopology.over S T := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      refine Precoverage.generate_mem_toGrothendieck ?_
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, ⟨x, hx x⟩, rfl⟩,
        fun x => ⟨inferInstanceAs (Flat (V x).ι), inferInstanceAs (LocallyOfFinitePresentation (V x).ι)⟩⟩
    have hlocal (x : T.left) :
        (picardFunctorGrp f).map (j x).op (picardLineBundleClass f T L) = 1 := by
      rw [picardLineBundleClass_map]
      let a := baseChangeMap f (j x)
      let L' := (LineBundle.pullback a).obj L
      let U := g ⁻¹ᵁ V x
      obtain ⟨e⟩ := hV x
      have er : L.obj.restrict U.ι ≅
          (Scheme.Modules.restrictFunctor U.ι).obj
            (SheafOfModules.unit (pullback f T.hom).ringCatSheaf) :=
        (Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫ e ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm
      have ha (z : (pullback f (W x).hom : Scheme.{u})) : a z ∈ U := by
        change g (a z) ∈ V x
        rw [← Scheme.Hom.comp_apply, baseChangeMap_snd, Scheme.Hom.comp_apply]
        exact ((pullback.snd f (W x).hom) z).2
      obtain ⟨e'⟩ := nonempty_pullback_iso_of_restrict_iso U er a ha
      have h' : L'.schemePic = 1 := Scheme.Pic.eq_iff_nonempty_iso.mpr
        ⟨L'.schemePicIso ≪≫ e' ≪≫ Scheme.Modules.pullbackObjUnitIso a ≪≫
          Scheme.Pic.oneIso.symm⟩
      change toPicardFunctorHom f (W x) L'.schemePic = 1
      rw [h', map_one]
    have hEq : picardLineBundleClass f T L =
        (1 : (picardFunctorGrp f).obj (op T)) := by
      apply (((isSheaf_iff_isSheaf_of_type _ _).1 (picardFunctor f).property).isSeparated _
        hR).ext
      rintro Y _ ⟨Z, a, _, ⟨x⟩, rfl⟩
      change (picardFunctorGrp f).map (a ≫ j x).op (picardLineBundleClass f T L) =
        (picardFunctorGrp f).map (a ≫ j x).op 1
      rw [op_comp, Functor.map_comp_apply, hlocal, map_one, map_one]
    exact hEq

/-- On an iterated pullback family, local triviality is equivalent to neutrality
of the restriction of the original relative class. -/
theorem picardLineBundleClass_map_eq_one_iff_locallyIsoOver {X S Y : Scheme.{u}}
    (f : X ⟶ S) (T : Over S) (L : LineBundle (pullback f T.hom)) (ψ : Y ⟶ T.left)
    (hf : ∀ V : Over T.left, IsIso (pushforwardUnitMap
      (pullback.snd (pullback.snd f T.hom) V.hom))) :
    let b : Over.mk (ψ ≫ T.hom) ⟶ T := Over.homMk ψ
    (picardFunctorGrp f).map b.op (picardLineBundleClass f T L) = 1 ↔
      Scheme.Modules.LocallyIsoOver (pullback.snd (pullback.snd f T.hom) ψ)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd f T.hom) ψ)).obj L.obj)
        (SheafOfModules.unit (pullback (pullback.snd f T.hom) ψ).ringCatSheaf) := by
  let g := pullback.snd f T.hom
  let V := Over.mk ψ
  let b : (Over.map T.hom).obj V ⟶ T := Over.homMk ψ
  let hsq := IsPullback.of_hasPullback f T.hom
  let e := picardFunctorIsoOfIsPullback hsq
  let q := pullback.fst g ψ
  let N := (LineBundle.pullback q).obj L
  have hmap : (pullbackIsoOfIsPullback hsq V).hom ≫ baseChangeMap f b = q := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst]
      exact pullbackIsoOfIsPullback_hom_fst hsq V
    · rw [Category.assoc, baseChangeMap_snd]
      exact (pullbackIsoOfIsPullback_hom_snd_assoc hsq V ψ).trans pullback.condition.symm
  have hx : e.hom.app (op V) ((picardFunctorGrp f).map b.op (picardLineBundleClass f T L)) =
      picardLineBundleClass g V N := by
    rw [picardLineBundleClass_map]
    change (picardFunctorIsoOfIsPullback hsq).hom.app (op V) ((toPicardFunctor f).app _
      ((LineBundle.pullback (baseChangeMap f b)).obj L).schemePic) = _
    rw [picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor]
    simp only [picardLineBundleClass, toPicardFunctorHom_apply, N, LineBundle.schemePic_pullback,
      ← Scheme.Pic.map_comp, hmap]
    rfl
  have h1 := picardBaseChangeHom_app_one hsq V
  change (picardFunctorGrp f).map b.op (picardLineBundleClass f T L) = 1 ↔ _
  refine Iff.trans ?_ (picardLineBundleClass_eq_one_iff_locallyIsoOver g hf V N)
  have hi := (mono_iff_injective (e.hom.app (op V))).mp inferInstance
  constructor
  · intro h
    exact hx.symm.trans ((congrArg (fun z => e.hom.app (op V) z) h).trans h1)
  · intro h
    exact hi (hx.trans (h.trans h1.symm))

end Langlands.AlgebraicGeometry.Picard
