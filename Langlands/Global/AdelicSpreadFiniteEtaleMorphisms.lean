import Langlands.AlgebraicGeometry.ProperEtaleSpreading
import Langlands.Global.AdelicSpreadFiniteModelMorphisms
import Langlands.GroupScheme.IntegralModel.PrincipalOpenFibers

/-! # Finite étale morphisms over rings of S-integers -/

noncomputable section

universe u v

set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open scoped NumberField

namespace Langlands.Global

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms

variable (K : Type u) [Field K] [NumberField K]

local notation "𝒪[" S "]" => Set.integer (R := 𝓞 K) S K
local notation "B[" S "]" => Spec (CommRingCat.of (𝒪[S]))
local notation "η[" S "]" => Spec.map
  (CommRingCat.ofHom (Subring.subtype (Subalgebra.toSubring (𝒪[S]))))

private lemma numberFieldSIntegers_isFractionRing (S : Finset (FinitePlace K)) :
    IsFractionRing (𝒪[S]) K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  refine ⟨algebraMap (𝓞 K) (𝒪[S]) a, algebraMap (𝓞 K) (𝒪[S]) b, ?_⟩
  simpa only [← IsScalarTower.algebraMap_apply] using hab.symm

private lemma exists_numberFieldSIntegers_map_range_subset (S : Finset (FinitePlace K))
    (V : (B[S]).Opens) (s : (Spec (CommRingCat.of K))) (hs : η[S] s ∈ V) :
    ∃ T : AdelicLevelIndexAbove S,
      Set.range (Spec.map (CommRingCat.ofHom (numberFieldSIntegersMap K T.property))) ⊆ V := by
  obtain ⟨_, ⟨r, rfl⟩, hr, hV⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := 𝒪[S])).exists_subset_of_mem_open
      hs V.isOpen
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [PrimeSpectrum.basicOpen_zero] at hr
  obtain ⟨T, hu⟩ := exists_numberFieldSIntegers_isUnit K S r hr0
  refine ⟨T, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply hV
  change PrimeSpectrum.comap (numberFieldSIntegersMap K T.property) x ∈ PrimeSpectrum.basicOpen r
  rw [PrimeSpectrum.mem_basicOpen]
  exact x.asIdeal.notMem_of_isUnit hu

/-- A finite family of morphisms over the ring of `S`-integers, with proper
sources and with targets separated and locally of finite type over that ring,
becomes finite étale over one
larger ring of `T`-integers if each morphism is étale on the generic fibre. -/
theorem exists_numberFieldLevelModelFiniteEtale {ι : Type v} [Finite ι]
    (S : Finset (FinitePlace K)) (X Z : ι → Over (B[S]))
    [∀ a, IsProper (X a).hom] [∀ a, IsSeparated (Z a).hom]
    [∀ a, LocallyOfFiniteType (Z a).hom]
    (f : ∀ a, X a ⟶ Z a)
    (hf : ∀ a, Etale ((Over.pullback η[S]).map (f a)).left) :
    ∃ T : AdelicLevelIndexAbove S, ∀ a,
      Etale ((Over.pullback (Spec.map (CommRingCat.ofHom
        (numberFieldSIntegersMap K T.property)))).map (f a)).left ∧
      IsFinite ((Over.pullback (Spec.map (CommRingCat.ofHom
        (numberFieldSIntegersMap K T.property)))).map (f a)).left := by
  have : IsFractionRing (𝒪[S]) K := numberFieldSIntegers_isFractionRing K S
  have hflat : (algebraMap (𝒪[S]) K).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors (𝒪[S])))
  have : Flat η[S] := Flat.SpecMap_iff.mpr hflat
  have : IsPreimmersion η[S] :=
    IsPreimmersion.of_isLocalization (S := K) (nonZeroDivisors (𝒪[S]))
  have : IsNoetherianRing (𝒪[S]) := (adelicSIntegersNoetherian.2 K S).1
  let s : (Spec (CommRingCat.of K)) := ⟨⊥, Ideal.isPrime_bot⟩
  have h (a : ι) := by
    have : LocallyOfFiniteType ((f a).left ≫ (Z a).hom) := by
      rw [Over.w]
      infer_instance
    have : LocallyOfFiniteType (f a).left := locallyOfFiniteType_of_comp (f a).left (Z a).hom
    have : IsLocallyNoetherian (Z a).left := LocallyOfFiniteType.isLocallyNoetherian (Z a).hom
    letI := hf a
    exact Langlands.AlgebraicGeometry.exists_open_finiteEtale_of_baseChange η[S] (f a) s
  choose V hs hV using h
  have hmem : η[S] s ∈ (⨅ a, V a : (B[S]).Opens) := by
    change η[S] s ∈ ((⨅ a, V a : (B[S]).Opens) : Set (B[S]))
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hs
  obtain ⟨T, hT⟩ := exists_numberFieldSIntegers_map_range_subset K S _ s hmem
  exact ⟨T, fun a => hV a _ (hT.trans (iInf_le V a))⟩

local notation "ιSpec[" h "]" => Spec.map (CommRingCat.ofHom (numberFieldSIntegersMap K h))

/-- Iterating base change along two inclusions of rings of integers agrees
with base change along their composite. -/
def numberFieldLevelModelBaseChangeCompIso {S T U : Finset (FinitePlace K)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (X : Over (B[S])) :
    numberFieldLevelModelBaseChange K hTU (numberFieldLevelModelBaseChange K hST X) ≅
      numberFieldLevelModelBaseChange K (hST.trans hTU) X :=
  numberFieldFixedModelPullbackCompIso K S X (T := ⟨T, hST⟩) (U := ⟨U, hST.trans hTU⟩) hTU

private lemma genericComparison_comp {S T U : Finset (FinitePlace K)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (X : Over (B[S])) :
    (Over.pullback η[U]).map (numberFieldLevelModelBaseChangeCompIso K hST hTU X).hom ≫
        (numberFieldModelGenericFiberBaseChangeIso K S (hST.trans hTU) X).hom =
      (numberFieldModelGenericFiberBaseChangeIso K T hTU
        (numberFieldLevelModelBaseChange K hST X)).hom ≫
        (numberFieldModelGenericFiberBaseChangeIso K S hST X).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [numberFieldLevelModelBaseChangeCompIso, numberFieldFixedModelPullbackCompIso,
      numberFieldModelGenericFiberBaseChangeIso, numberProductGenericFiberCompIso,
      numberFieldLevelModelBaseChange, Over.comp_left, Category.assoc, Over.pullback_map_left,
      pullback.lift_fst_assoc, modelPullbackCompIso_hom_left_fst_assoc,
      modelPullbackCompIso_hom_left_fst]
  · exact (Over.w _).trans (Over.w _).symm

private lemma property_of_comp_isos (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {B : Scheme.{u}} {X X' Z Z' : Over B} (eX : X ≅ X') (eZ : Z ≅ Z')
    {g : X ⟶ Z} {f : X' ⟶ Z'} (h : g ≫ eZ.hom = eX.hom ≫ f) (hf : P f.left) :
    P g.left := by
  have hl := congrArg (fun (t : X ⟶ Z') => t.left) h
  change g.left ≫ eZ.hom.left = eX.hom.left ≫ f.left at hl
  have : IsIso eZ.hom.left := (Over.forget B).map_isIso eZ.hom
  have : IsIso eX.hom.left := (Over.forget B).map_isIso eX.hom
  apply (MorphismProperty.cancel_right_of_respectsIso P g.left eZ.hom.left).mp
  rw [hl]
  exact (MorphismProperty.cancel_left_of_respectsIso P eX.hom.left f.left).mpr hf

/-- A finite family of étale morphisms on the generic fibres of models
extends to finite étale morphisms after one enlargement of the exceptional
set. The generic-fibre comparison is the canonical one for base change. -/
theorem exists_numberFieldLevelModelFiniteEtaleMorphisms {ι : Type v} [Finite ι]
    (S : Finset (FinitePlace K)) (X Z : ι → Over (B[S]))
    [∀ a, IsProper (X a).hom] [∀ a, IsSeparated (Z a).hom]
    [∀ a, LocallyOfFiniteType (Z a).hom]
    (f : ∀ a, numberFieldModelGenericFiber K S (X a) ⟶ numberFieldModelGenericFiber K S (Z a))
    (hf : ∀ a, Etale (f a).left) :
    ∃ (T : AdelicLevelIndexAbove S) (fT : ∀ a,
        numberFieldLevelModelBaseChange K T.property (X a) ⟶
          numberFieldLevelModelBaseChange K T.property (Z a)),
      ∀ a, Etale (fT a).left ∧ IsFinite (fT a).left ∧
        (Over.pullback η[T.val]).map (fT a) ≫
            (numberFieldModelGenericFiberBaseChangeIso K S T.property (Z a)).hom =
          (numberFieldModelGenericFiberBaseChangeIso K S T.property (X a)).hom ≫ f a := by
  have : ∀ a, LocallyOfFiniteType (X a).hom := fun a => inferInstance
  have : ∀ a, QuasiCompact (X a).hom := fun a => inferInstance
  obtain ⟨T, fT, hT⟩ := exists_numberFieldLevelModelMorphisms K S X Z f
  let XT := fun a => numberFieldLevelModelBaseChange K T.property (X a)
  let ZT := fun a => numberFieldLevelModelBaseChange K T.property (Z a)
  have : ∀ a, IsProper (XT a).hom := fun a => MorphismProperty.pullback_snd _ _ inferInstance
  have : ∀ a, IsSeparated (ZT a).hom := fun a => MorphismProperty.pullback_snd _ _ inferInstance
  have : ∀ a, LocallyOfFiniteType (ZT a).hom :=
    fun a => MorphismProperty.pullback_snd _ _ inferInstance
  have hEtale (a : ι) : Etale ((Over.pullback η[T.val]).map (fT a)).left :=
    property_of_comp_isos @Etale
      (numberFieldModelGenericFiberBaseChangeIso K S T.property (X a))
      (numberFieldModelGenericFiberBaseChangeIso K S T.property (Z a)) (hT a) (hf a)
  obtain ⟨U, hU⟩ := exists_numberFieldLevelModelFiniteEtale K T.val XT ZT fT hEtale
  let hSU := T.property.trans U.property
  let e (W : Over (B[S])) := numberFieldLevelModelBaseChangeCompIso K T.property U.property W
  let F := Over.pullback ιSpec[U.property]
  let G := Over.pullback η[U.val]
  let fU (a : ι) := (e (X a)).inv ≫ F.map (fT a) ≫ (e (Z a)).hom
  refine ⟨⟨U.val, hSU⟩, fU, fun a => ?_⟩
  have hw : fU a ≫ (e (Z a)).inv = (e (X a)).inv ≫ F.map (fT a) := by simp [fU]
  refine ⟨property_of_comp_isos @Etale (e _).symm (e _).symm hw (hU a).1,
    property_of_comp_isos @IsFinite (e _).symm (e _).symm hw (hU a).2, ?_⟩
  apply (cancel_epi (G.map (e (X a)).hom)).mp
  have hmap (W : Over (B[S])) := genericComparison_comp K T.property U.property W
  have hn := pullbackComp_naturality ιSpec[U.property] η[U.val] η[T.val]
    (by rw [← Spec.map_comp]; rfl) (XT a) (ZT a) (fT a)
  change G.map (F.map (fT a)) ≫
        (numberFieldModelGenericFiberBaseChangeIso K T.val U.property (ZT a)).hom =
      (numberFieldModelGenericFiberBaseChangeIso K T.val U.property (XT a)).hom ≫
        (Over.pullback η[T.val]).map (fT a) at hn
  change G.map (e (X a)).hom ≫ G.map (fU a) ≫
        (numberFieldModelGenericFiberBaseChangeIso K S hSU (Z a)).hom =
      G.map (e (X a)).hom ≫
        (numberFieldModelGenericFiberBaseChangeIso K S hSU (X a)).hom ≫ f a
  simp only [fU, Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [hmap (Z a), reassoc_of% hn, hT a, reassoc_of% (hmap (X a))]

end Langlands.Global
