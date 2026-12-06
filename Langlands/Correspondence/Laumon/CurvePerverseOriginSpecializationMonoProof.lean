import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs
import Langlands.Correspondence.Laumon.CohomologySheafConstructible
import Langlands.Correspondence.Laumon.OriginTraitPunctualFree
import Langlands.Correspondence.Laumon.TraitSpecializationAdjunction
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyPullback

/-! # Injectivity of perverse specialization at the origin -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem mono_map_of_natIso {C D : Type*} [Category* C] [Category* D] {L R : C ⥤ D}
    (e : L ≅ R) {X Y : C} (f : X ⟶ Y) (h : Mono (L.map f)) : Mono (R.map f) := by
  have : Mono (R.map f ≫ e.inv.app Y) := by
    rw [e.inv.naturality f]
    infer_instance
  exact mono_of_mono (R.map f) (e.inv.app Y)

private theorem mono_unit_of_iso {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {X Y : C} (e : X ≅ Y) (h : Mono (adj.unit.app X)) :
    Mono (adj.unit.app Y) := by
  have : Mono (adj.unit.app Y ≫ (L ⋙ R).map e.inv) := by
    rw [← adj.unit.naturality e.inv, Functor.id_map]
    infer_instance
  exact mono_of_mono (adj.unit.app Y) ((L ⋙ R).map e.inv)

private theorem eq_zero_of_map_eq_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {L : C ⥤ D} {R : D ⥤ C}
    [R.PreservesZeroMorphisms] (adj : L ⊣ R) {X Y : C} (f : X ⟶ Y)
    (hY : Mono (adj.unit.app Y)) (h : L.map f = 0) : f = 0 := by
  apply (cancel_mono (adj.unit.app Y)).mp
  simpa only [Functor.id_map, Functor.comp_map, h, Functor.map_zero, comp_zero, zero_comp]
    using adj.unit.naturality f

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "MΛ[" X "]" => Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)
local notation "DΛ[" X "]" => DerivedCategory MΛ[X]

private theorem mono_upperStar_of_mono_on_geometricPoint {Y U S : Scheme.{u}}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IrreducibleSpace Y] [IrreducibleSpace U]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (j : U ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (hj : Dense (Set.range j))
    (i : S ⟶ Y) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {N F : AdicSheaf ℓ Y} (f : N ⟶ F)
    (hF : ∀ (A : AdicSheaf ℓ Y) (g : A ⟶ F), (j)^*ᵃ[ℓ].map g = 0 → g = 0)
    (hN : IsAdicLisseSheaf N) (hFj : IsAdicLisseSheaf ((j)^*ᵃ[ℓ].obj F))
    (hi : Mono ((i)^*ᵃ[ℓ].map f)) :
    Mono ((j)^*ᵃ[ℓ].map f) := by
  let J := (j)^*ᵃ[ℓ]
  let f' := J.map f
  have hk : IsAdicLisseSheaf (kernel f') :=
    ((hN.upperStar j).kernel_cokernel_of_irreducibleSpace hFj f').1
  obtain ⟨G, hG, ⟨e⟩⟩ :=
    hN.exists_upperStar_iso_of_mono_of_isIntegrallyClosed_stalk hY j hk (kernel.ι f')
  obtain ⟨m, hm⟩ := (hN.adicUpperStar_map_bijective_of_isIntegrallyClosed_stalk hY j hj G).2
    (e.hom ≫ kernel.ι f')
  let adj := adicUpperStarLowerStarAdjunction ℓ j
  have hmj : Mono (J.map m) := by
    change Mono ((j)^*ᵃ[ℓ].map m)
    rw [hm]
    infer_instance
  have hgUnit : IsIso (adj.unit.app G) :=
    hG.isIso_adicUpperStarLowerStarAdjunction_unit_app_of_isIntegrallyClosed hY j hj
  have hm' : Mono m := by
    have hmap : Mono ((j)_*ᵃ[ℓ].map (J.map m)) :=
      @Functor.map_mono _ _ _ _ (j)_*ᵃ[ℓ] inferInstance _ _ (J.map m) hmj
    have hunit : Mono (adj.unit.app G) :=
      @IsSplitMono.mono _ _ _ _ _ (@IsSplitMono.of_iso _ _ _ _ _ hgUnit)
    have hcomp := mono_comp' hunit hmap
    have he := adj.unit.naturality m
    change m ≫ adj.unit.app N = adj.unit.app G ≫ (j)_*ᵃ[ℓ].map (J.map m) at he
    rw [← he] at hcomp
    exact mono_of_mono m (adj.unit.app N)
  have hmf : m ≫ f = 0 := hF G (m ≫ f) (by
    rw [Functor.map_comp, hm, Category.assoc, kernel.condition, comp_zero])
  let I := (i)^*ᵃ[ℓ]
  have hm₀ : I.map m = 0 := by
    apply (cancel_mono (I.map f)).mp
    rw [← Functor.map_comp, hmf, Functor.map_zero, zero_comp]
  have hmI : Mono (I.map m) := I.map_mono m
  have hGI : IsZero (I.obj G) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← cancel_mono (I.map m), Category.id_comp, zero_comp, hm₀])
  have hstalk : IsZero (((geometricStalkFunctor ℓ s) ⋙ WeilCoefficients.toModuleCat ℓ).obj
      (I.obj G)) := Functor.map_isZero _ hGI
  have hG₀ : IsZero G :=
    (hG.isZero_iff_finrank_geometricStalkFunctor_eq_zero (s ≫ i)).2 (by
      rw [← finrank_geometricStalkFunctor_upperStar i G s]
      have : Subsingleton
          ↥((WeilCoefficients.toModuleCat ℓ).obj ((geometricStalkFunctor ℓ s).obj (I.obj G))) :=
        ModuleCat.isZero_iff_subsingleton.mp hstalk
      exact Module.finrank_zero_of_subsingleton)
  exact Preadditive.mono_of_isZero_kernel f' ((J.map_isZero hG₀).of_iso e.symm)

private def adicHomologyPullbackIso {X Y : Scheme.{u}} (p : X ⟶ Y) (K : DΛ[Y]) (n : ℤ) :
    (p)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ Y).inverse.obj
      ((DerivedCategory.homologyFunctor MΛ[Y] n).obj K)) ≅
    (adicSheafEquivCondensedMod ℓ X).inverse.obj
      ((DerivedCategory.homologyFunctor MΛ[X] n).obj (L((p)^*⟦Λ⟧).obj K)) :=
  (upperStarCondensedModInverseIso ℓ p).symm.app _ ≪≫
    (adicSheafEquivCondensedMod ℓ X).inverse.mapIso ((leftDerivedUpperStarHomologyIso Λ p n).app K)

private theorem eq_zero_of_adicUpperStar_map_eq_zero
    {X U : Scheme.{u}} (j : U ⟶ X) {F : MΛ[X]}
    (hF : Mono ((upperStarLowerStarAdjunction Λ j).unit.app F))
    (A : AdicSheaf ℓ X) (g : A ⟶ (adicSheafEquivCondensedMod ℓ X).inverse.obj F)
    (hg : (j)^*ᵃ[ℓ].map g = 0) : g = 0 := by
  let E := adicSheafEquivCondensedMod ℓ X
  let e := E.counitIso.app F
  let f := E.functor.map g ≫ e.hom
  have hcomp : (j)^*⟦Λ⟧.map (E.functor.map g) = 0 := by
    let c := adicUpperStarCompCondensedModIso ℓ j
    have w := c.hom.naturality g
    simp only [Functor.comp_map, hg, Functor.map_zero, zero_comp] at w
    apply (cancel_epi (c.hom.app A)).mp
    rw [comp_zero]
    exact w.symm
  have hf : f = 0 := eq_zero_of_map_eq_zero (upperStarLowerStarAdjunction Λ j) f hF (by
    rw [Functor.map_comp, hcomp, zero_comp])
  apply E.functor.map_injective
  rw [Functor.map_zero]
  exact (cancel_mono e.hom).mp (by rw [zero_comp]; exact hf)

private theorem mono_genericHomologyMap_of_mono_adicUpperStar {U Y : Scheme.{u}} (j : U ⟶ Y)
    {A B : DΛ[Y]} (f : A ⟶ B) (n : ℤ)
    (h : Mono ((j)^*ᵃ[ℓ].map
      ((adicSheafEquivCondensedMod ℓ Y).inverse.map ((DerivedCategory.homologyFunctor _ n).map f)))) :
    Mono ((DerivedCategory.homologyFunctor _ n).map (L((j)^*⟦Λ⟧).map f)) := by
  let g := (DerivedCategory.homologyFunctor MΛ[Y] n).map f
  have hg : Mono ((j)^*⟦Λ⟧.map g) :=
    Functor.mono_of_mono_map (adicSheafEquivCondensedMod ℓ U).inverse
      (mono_map_of_natIso (upperStarCondensedModInverseIso ℓ j).symm g h)
  exact mono_map_of_natIso (leftDerivedUpperStarHomologyIso Λ j n) f hg

private theorem mono_adicHomologyPullback_of_isIso {X Y : Scheme.{u}} (i : X ⟶ Y)
    {N M : DΛ[Y]} (a : N ⟶ M) (n : ℤ)
    (ha : IsIso (L((i)^*⟦Λ⟧).map a)) :
    Mono ((i)^*ᵃ[ℓ].map
      ((adicSheafEquivCondensedMod ℓ Y).inverse.map ((DerivedCategory.homologyFunctor _ n).map a))) := by
  let H := DerivedCategory.homologyFunctor MΛ[X] n
  have : IsIso (H.map (L((i)^*⟦Λ⟧).map a)) := H.map_isIso _
  have hᵢ : Mono (H.map (L((i)^*⟦Λ⟧).map a)) := inferInstance
  have hcomp : Mono ((i)^*⟦Λ⟧.map ((DerivedCategory.homologyFunctor MΛ[Y] n).map a)) :=
    mono_map_of_natIso (leftDerivedUpperStarHomologyIso Λ i n).symm a hᵢ
  exact mono_map_of_natIso (upperStarCondensedModInverseIso ℓ i)
    ((DerivedCategory.homologyFunctor MΛ[Y] n).map a)
    (@Functor.map_mono _ _ _ _ (adicSheafEquivCondensedMod ℓ X).inverse inferInstance _ _ _ hcomp)

private theorem endTrait_normal_stalks {k : Type u} [Field k] (x : endTrait k .zero) :
    IsDomain ((endTrait k .zero).presheaf.stalk x) ∧
      IsIntegrallyClosed ((endTrait k .zero).presheaf.stalk x) := by
  refine ⟨inferInstance, ?_⟩
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra (endRing k) ((endTrait k .zero).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra (endRing k) x
  have : IsLocalization.AtPrime ((endTrait k .zero).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (endRing k) x
  exact isIntegrallyClosed_of_isLocalization ((endTrait k .zero).presheaf.stalk x)
    x.asIdeal.primeCompl
    (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero (fun h ↦ ha (h ▸ Ideal.zero_mem _)))

variable {k : Type u} [Field k]

local notation "T₀" => endTrait k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k
local notation "H₁[" X "]" => DerivedCategory.homologyFunctor MΛ[X] (-1)
local notation "E[" X "]" => Equivalence.inverse (adicSheafEquivCondensedMod ℓ X)

private theorem isAdicConstructible_originHomology
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsAdicConstructibleSheaf (E[T₀].obj (H₁[T₀].obj (localFourierOriginRestriction ℓ K))) := by
  have : IsNoetherian (affineLine k) := isNoetherian_left (fourierLine k)
  exact ((isAdicConstructibleSheaf_curveCohomologySheaf ℓ (affineLine k) K (-1)).upperStar
    (endTraitToChart k .zero)).of_iso
      (adicHomologyPullbackIso ℓ (endTraitToChart k .zero) K.obj (-1))

private theorem isAdicLisse_closedPullbackHomology (M : DΛ[T₀])
    (hM : IsAdicConstructibleSheaf (E[T₀].obj (H₁[T₀].obj M))) :
    IsAdicLisseSheaf (E[T₀].obj (H₁[T₀].obj (traitClosedPullback Λ M))) :=
  (((hM.upperStar i₀).isAdicLisseSheaf_of_isField.of_iso
    (adicHomologyPullbackIso ℓ i₀ M (-1))).upperStar b₀).of_iso
      (adicHomologyPullbackIso ℓ b₀ (L((i₀)^*⟦Λ⟧).obj M) (-1))

private theorem mono_adicHomologySpecializationClosed (M : DΛ[T₀])
    (h : IsIso (traitSectionsRestriction Λ M)) :
    Mono ((i₀)^*ᵃ[ℓ].map (E[T₀].map (H₁[T₀].map (traitSpecializationMap Λ M h)))) := by
  let a := traitSpecializationMap Λ M h
  have hᵢ : IsIso (L((i₀)^*⟦Λ⟧).map a) := by
    change IsIso (L((i₀)^*⟦Λ⟧).map (traitSpecializationMap Λ M h))
    rw [leftDerivedUpperStar_map_traitSpecializationMap]
    infer_instance
  exact mono_adicHomologyPullback_of_isIso ℓ i₀ a (-1) hᵢ

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

private theorem mono_originHomologyUnit
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    Mono ((upperStarLowerStarAdjunction Λ j₀).unit.app
      (H₁[T₀].obj (localFourierOriginRestriction ℓ K))) :=
  mono_unit_of_iso (upperStarLowerStarAdjunction Λ j₀)
    ((leftDerivedUpperStarHomologyIso Λ (endTraitToChart k .zero) (-1)).app K.obj)
    (mono_originTraitGenericUnit k ℓ K hK)

private theorem mono_genericSpecializationHomology
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K))) :
    Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      (L((j₀)^*⟦Λ⟧).map (traitSpecializationMap Λ (localFourierOriginRestriction ℓ K) h))) := by
  let M := localFourierOriginRestriction ℓ K
  let a := traitSpecializationMap Λ M h
  let f := E[T₀].map (H₁[T₀].map a)
  have hF := isAdicConstructible_originHomology ℓ K
  have hj : Dense (Set.range j₀) :=
    (IsOpenImmersion.isOpen_range j₀).dense (Set.range_nonempty j₀)
  let s := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  exact mono_genericHomologyMap_of_mono_adicUpperStar ℓ j₀ a (-1)
    (mono_upperStar_of_mono_on_geometricPoint ℓ endTrait_normal_stalks j₀ hj i₀ s f
      (eq_zero_of_adicUpperStar_map_eq_zero ℓ j₀ (mono_originHomologyUnit ℓ K hK))
      (isAdicLisse_closedPullbackHomology ℓ M hF)
      ((hF.upperStar j₀).isAdicLisseSheaf_of_isField)
      (mono_adicHomologySpecializationClosed ℓ M h))

/-- The degree `−1` specialization morphism of a curve-perverse complex is monic on
the generic point of the arithmetic origin trait. -/
theorem curvePerverseOriginSpecializationMono : CurvePerverseOriginSpecializationMonoStatement.{u} :=
  fun _ _ _ l _ _ K hK h ↦ mono_genericSpecializationHomology l K hK h

end Langlands.Henniart.Laumon
