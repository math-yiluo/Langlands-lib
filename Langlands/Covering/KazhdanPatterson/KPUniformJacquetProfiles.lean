import Langlands.Covering.KazhdanPatterson.KPRegularUniformInduction
import Langlands.Covering.KazhdanPatterson.KPUniformWords
import Langlands.Representation.Filtration.CentralSplitInjection
import Langlands.Representation.Category.FiniteGenerationExhaustion
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Derivative.ShortExactFunctorLaws
import Langlands.Representation.Category.ExactFunctor
import Langlands.Covering.KazhdanPatterson.KPLeviInducedJacquetShuffle
import Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof

/-! # Jacquet profiles of subquotients of a regular uniform induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleSocle)
open CuspidalSupport (blockMap blockIndex_blockPermutation)
open Geometric (blockIndex blockIndex_index)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- A representation `X` of the whole cover has the Jacquet profile `e` relative to `A` when its
normalized Jacquet module along the uniform covered Levi has a nonzero morphism to the conjugate
of `A` by the canonical lift of the block permutation `e`. -/
def HasKPUniformProfile (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (e : Equiv.Perm (Fin m)) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  ∃ f : (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj X ⟶
      (conjugationFunctor (kpUniformPermutationLift hd σ e)
        (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A, f ≠ 0

/-- The underlying map of an isomorphism of smooth representations is injective. -/
private theorem hom_injective_of_iso {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) : Function.Injective (SmoothRep.hom e.hom) := by
  intro x y hxy
  have hx : SmoothRep.hom (e.hom ≫ e.inv) x = SmoothRep.hom e.inv (SmoothRep.hom e.hom x) := rfl
  have hy : SmoothRep.hom (e.hom ≫ e.inv) y = SmoothRep.hom e.inv (SmoothRep.hom e.hom y) := rfl
  rw [e.hom_inv_id] at hx hy
  exact hx.trans ((congrArg (SmoothRep.hom e.inv) hxy).trans hy.symm)

/-- A morphism followed by an isomorphism is zero only if the morphism is zero. -/
private theorem comp_iso_ne_zero {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : SmoothRep.{0, u, u} ℂ G} (g : X ⟶ Y) (hg : g ≠ 0) (e : Y ≅ Z) : g ≫ e.hom ≠ 0 := by
  intro h
  apply hg
  have h' : (g ≫ e.hom) ≫ e.inv = 0 := by rw [h, Limits.zero_comp]
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

variable {hd σ D hn}

local notation "Ind" => Functor.obj (kpLeviInduction σ D hn (Finset.subset_univ I))

/-- Normalized Jacquet restriction along the uniform covered Levi is exact. -/
theorem kpUniformJacquet_exact :
    letI := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners
      (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact kpLeviJacquet_mapsShortExactIntertwiners σ D hn (Finset.subset_univ I)
    ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.1 I Finset.univ (Finset.subset_univ I))

/-- A profile of a quotient is a profile of the source. -/
theorem HasKPUniformProfile.of_surjective
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    {X Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (q : letI := D.topology; X ⟶ Y)
    (hq : letI := D.topology; Function.Surjective (SmoothRep.hom q)) {e : Equiv.Perm (Fin m)}
    (h : HasKPUniformProfile hd σ D hn A Y e) : HasKPUniformProfile hd σ D hn A X e := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨f, hf⟩ := h
  have hs := Derivative.LevelCalculus.map_surjective_of_exact
    (kpUniformJacquet_exact (hd := hd) (σ := σ) (D := D) (hn := hn)) q hq
  refine ⟨(kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).map q ≫ f, ?_⟩
  intro h0
  apply hf
  apply SmoothRep.hom_ext'
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact congrArg (fun φ => SmoothRep.hom φ x) h0

/-- Frobenius reciprocity: a profile is a nonzero morphism into the induction of the
corresponding conjugate. -/
theorem hasKPUniformProfile_iff_exists_hom
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (e : Equiv.Perm (Fin m)) :
    letI := D.topology
    HasKPUniformProfile hd σ D hn A X e ↔
      ∃ g : X ⟶ Ind ((conjugationFunctor (kpUniformPermutationLift hd σ e)
            (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A), g ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let hI : I ⊆ Finset.univ := Finset.subset_univ I
  let IndF := kpLeviInduction.{u, u} σ D hn hI
  let : IndF.PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners IndF
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hI
        ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.2.1 I Finset.univ hI))
  let adj := kpLeviFirstAdjunction σ D hn hI
  let T := (conjugationFunctor (kpUniformPermutationLift hd σ e)
    (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A
  have h0 : adj.homEquiv X T 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨adj.homEquiv X T f, fun h => hf ?_⟩
    exact (adj.homEquiv X T).injective (h.trans h0.symm)
  · rintro ⟨g, hg⟩
    refine ⟨(adj.homEquiv X T).symm g, fun h => hg ?_⟩
    calc
      g = adj.homEquiv X T ((adj.homEquiv X T).symm g) :=
        ((adj.homEquiv X T).apply_symm_apply g).symm
      _ = 0 := by rw [h, h0]

/-- Profiles increase along subrepresentations of the induction: if `Z ⊆ Y ⊆ Ind A` and `Z` has
the profile `e`, so does `Y`. -/
theorem HasKPUniformProfile.of_injective
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    {Y Z : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (ι : letI := D.topology; Y ⟶ Ind A)
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (κ : letI := D.topology; Z ⟶ Y)
    (hκ : letI := D.topology; Function.Injective (SmoothRep.hom κ)) {e : Equiv.Perm (Fin m)}
    (h : HasKPUniformProfile hd σ D hn A Z e) : HasKPUniformProfile hd σ D hn A Y e := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, ρ, hρ, hinj, hgr⟩ :=
    kpUniformSelfJacquet_centralFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hA χ hχ hreg
  obtain ⟨j, rfl⟩ := ρ.surjective e
  obtain ⟨f, hf⟩ := h
  have hT := conjugationFunctor_obj_central hd σ D A χ hχ
    (kpUniformPermutationLift_normalizes_standard hd σ (ρ j))
  obtain ⟨g, hg⟩ := CentralCharacterSplitting.exists_smoothGradedObject_hom_of_injective_comp
    (kpUniformJacquet_exact (hd := hd) (σ := σ) (D := D) (hn := hn)) s _ hinj hgr ι hι κ hκ j hT
    f hf
  obtain ⟨E⟩ := hρ j
  exact ⟨g ≫ E.hom, comp_iso_ne_zero g hg E⟩

/-- For a short exact sequence `Y → Ind A → Q`, every profile occurs in `Y` or in `Q`. -/
theorem hasKPUniformProfile_or_of_isShortExact
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (hirr : letI := D.topology; A.IsIrreducible)
    {Y Q : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    {ι : letI := D.topology; Y ⟶ Ind A} {q : letI := D.topology; Ind A ⟶ Q}
    (hex : letI := D.topology; Derivative.LevelCalculus.IsShortExact ι q)
    (e : Equiv.Perm (Fin m)) :
    HasKPUniformProfile hd σ D hn A Y e ∨ HasKPUniformProfile hd σ D hn A Q e := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, ρ, hρ, hinj, hgr⟩ :=
    kpUniformSelfJacquet_centralFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hA χ hχ hreg
  obtain ⟨j, rfl⟩ := ρ.surjective e
  obtain ⟨E⟩ := hρ j
  have hnt : Nontrivial A :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ I)) A.representation.asModule
  have hnt' : Nontrivial ((conjugationFunctor (kpUniformPermutationLift hd σ (ρ j))
      (kpUniformPermutationLift_normalizes_standard hd σ (ρ j))).obj A) := hnt
  have : Nontrivial (s.smoothGradedObject j) := (hom_injective_of_iso E.symm).nontrivial
  rcases CentralCharacterSplitting.exists_smoothGradedObject_hom_of_isShortExact
      (kpUniformJacquet_exact (hd := hd) (σ := σ) (D := D) (hn := hn)) s _ hinj hgr hex j with
    ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl ⟨g ≫ E.hom, comp_iso_ne_zero g hg E⟩
  · exact Or.inr ⟨g ≫ E.hom, comp_iso_ne_zero g hg E⟩

/-- Every profile of the irreducible socle of `Ind A` is a profile of any representation with a
nonzero morphism to `Ind A`. -/
theorem HasKPUniformProfile.of_socle
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (hfin : letI := D.topology; (Ind A).HasFiniteLength)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; IsIrreducibleSocle (Ind A).representation V.representation)
    {Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (g : letI := D.topology; Y ⟶ Ind A) (hg : g ≠ 0) {e : Equiv.Perm (Fin m)}
    (h : HasKPUniformProfile hd σ D hn A V e) : HasKPUniformProfile hd σ D hn A Y e := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let Im := SmoothRep.image g
  let ι := SmoothRep.imageι g
  have hι : Function.Injective (SmoothRep.hom ι) := SmoothRep.subtype_injective _ _
  have hne : ∃ y, SmoothRep.hom g y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hg
    apply SmoothRep.hom_ext'
    ext y
    exact hcon y
  obtain ⟨y, hy⟩ := hne
  have : Nontrivial Im := ⟨⟨⟨SmoothRep.hom g y, ⟨y, rfl⟩⟩, 0, fun h0 =>
    hy (congrArg Subtype.val h0)⟩⟩
  have hImfin : Im.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective ι hι hfin
  let j := hV.finiteLengthSubobjectEmbedding hImfin (SmoothRep.hom ι) hι
  have hIm : HasKPUniformProfile hd σ D hn A Im e :=
    HasKPUniformProfile.of_injective A hA χ hχ hreg ι hι (SmoothRep.ofHom j.1) j.2 h
  obtain ⟨q, hq⟩ := SmoothRep.image_isQuotient g
  exact HasKPUniformProfile.of_surjective A q hq hIm

section Composition

private theorem uniform_blockIndex_perm (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B ((B).blockPermutation e x) = e.symm (blockIndex B x) :=
  blockIndex_blockPermutation B e x

private theorem uniform_blockIndex_perm_symm (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) := by
  have h := uniform_blockIndex_perm (hd := hd) e (((B).blockPermutation e).symm x)
  have h' : blockIndex B x = e.symm (blockIndex B (((B).blockPermutation e).symm x)) := by
    simpa only [Equiv.apply_symm_apply] using h
  exact ((congrArg e h').trans (e.apply_symm_apply _)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpStandardLevi_uniform_eq : kpStandardLevi σ I = leviPreimage B σ := by
  rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]

/-- Conjugating twice by canonical block lifts is conjugating once by the lift of the
product: `ᵉ(ᶠA) ≅ ^(f * e)A`. -/
def kpUniformConjCompIso (e f : Equiv.Perm (Fin m))
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    (conjugationFunctor (kpUniformPermutationLift hd σ e)
        (kpUniformPermutationLift_normalizes_standard hd σ e)).obj
      ((conjugationFunctor (kpUniformPermutationLift hd σ f)
        (kpUniformPermutationLift_normalizes_standard hd σ f)).obj A) ≅
      (conjugationFunctor (kpUniformPermutationLift hd σ (f * e))
        (kpUniformPermutationLift_normalizes_standard hd σ (f * e))).obj A := by
  let : TopologicalSpace σ.Extension := D.topology
  exact conjugationFunctorCompIsoApp (kpUniformPermutationLift hd σ f)
      (kpUniformPermutationLift hd σ e) (kpUniformPermutationLift_normalizes_standard hd σ f)
      (kpUniformPermutationLift_normalizes_standard hd σ e) A ≪≫
    conjugationFunctorObjIsoOfInvMulMem
      (kpUniformPermutationLift_normalizes_standard hd σ (f * e))
      (conjugationMembership_mul (kpUniformPermutationLift hd σ f)
        (kpUniformPermutationLift hd σ e) (kpUniformPermutationLift_normalizes_standard hd σ f)
        (kpUniformPermutationLift_normalizes_standard hd σ e))
      (kpUniformPermutationLift_mul_mem hd σ f e) A

/-- Changing the base representation by a canonical block lift multiplies the profile. -/
theorem hasKPUniformProfile_conj_iff
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (e f : Equiv.Perm (Fin m)) :
    HasKPUniformProfile hd σ D hn
        (letI := D.topology
        (conjugationFunctor (kpUniformPermutationLift hd σ f)
          (kpUniformPermutationLift_normalizes_standard hd σ f)).obj A) X e ↔
      HasKPUniformProfile hd σ D hn A X (f * e) := by
  let : TopologicalSpace σ.Extension := D.topology
  let E := kpUniformConjCompIso (hd := hd) (D := D) e f A
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g ≫ E.hom, comp_iso_ne_zero g hg E⟩
  · rintro ⟨g, hg⟩
    exact ⟨g ≫ E.inv, comp_iso_ne_zero g hg E.symm⟩

end Composition

section Shuffle

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_eq_of_ne {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) {v : V} (hv : T v ≠ 0) {a b : ℂ}
    (h : T (a • v) = b • T v) : a = b := by
  rw [map_smul] at h
  exact smul_left_injective ℂ hv h

/-- Under a regular central character, a representation of the uniform covered Levi on which the
center acts by the character of the `e₀`-conjugate maps nontrivially only to the `e₀`-conjugate
among the conjugates of `A`. -/
theorem eq_of_hom_ne_zero_of_central
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    {V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)} (e₀ : Equiv.Perm (Fin m))
    (hV : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : V),
      V.representation (z : kpStandardLevi σ I) v =
        ((χ.comp (kpUniformCenterConjHom hd σ
          (kpUniformPermutationLift_normalizes_standard hd σ e₀))) z : ℂ) • v)
    (e : Equiv.Perm (Fin m))
    (g : letI := D.topology; V ⟶ (conjugationFunctor (kpUniformPermutationLift hd σ e)
      (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A)
    (hg : g ≠ 0) : e = e₀ := by
  let : TopologicalSpace σ.Extension := D.topology
  have hne : ∃ v, SmoothRep.hom g v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hg
    apply SmoothRep.hom_ext'
    ext v
    exact hcon v
  obtain ⟨v, hv⟩ := hne
  let T := (SmoothRep.hom g).toLinearMap
  have hT := conjugationFunctor_obj_central hd σ D A χ hχ
    (kpUniformPermutationLift_normalizes_standard hd σ e)
  apply injective_centralConj_of_regular hd σ χ hreg
  apply MonoidHom.ext
  intro z
  symm
  apply Units.ext
  apply scalar_eq_of_ne T hv
  have hint : T (V.representation (z : kpStandardLevi σ I) v) =
      _ := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom g)
        (z : kpStandardLevi σ I) v
  rw [hV z v] at hint
  exact hint.trans (hT z (T v))

/-- Transport of a Jacquet quotient along an equality of root sets. -/
private theorem exists_hom_of_roots_eq {I' J : Finset (Fin (m * d - 1))} (hI' : I' = I)
    (hIJ : I ⊆ J) (hI'J : I' ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (T : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) (x : σ.Extension)
    (hx : ∀ y : σ.Extension, y ∈ kpStandardLevi σ I' ↔ x⁻¹ * y * x ∈ kpStandardLevi σ I)
    (g : letI := D.topology;
      (kpLeviJacquet.{u, u} σ D hn hI'J).obj A ⟶ (conjugationFunctor x hx).obj T)
    (hg : g ≠ 0) :
    ∃ (hx' : ∀ y : σ.Extension, y ∈ kpStandardLevi σ I ↔ x⁻¹ * y * x ∈ kpStandardLevi σ I)
      (g' : letI := D.topology;
        (kpLeviJacquet.{u, u} σ D hn hIJ).obj A ⟶ (conjugationFunctor x hx').obj T), g' ≠ 0 := by
  subst hI'
  exact ⟨hx, g, hg⟩

private theorem uniform_size_of_eq (C : BlockShape (m * d)) (hC : C = B) (i : Fin C.length) :
    C.size i = d := by
  subst hC
  rfl

private theorem uniform_order_of_eq (C : BlockShape (m * d)) (hC : C = B) (E : BlockShape (m * d))
    (w : Equiv.Perm (Fin (m * d)))
    (hord : ∀ {i j : Fin C.length}, i < j →
      blockIndex E (C.index i ⟨0, C.positive i⟩) = blockIndex E (C.index j ⟨0, C.positive j⟩) →
        blockMap C C w.symm i < blockMap C C w.symm j) :
    ∀ (i j : Fin m), i < j →
      blockIndex E ((B).index i ⟨0, hd⟩) = blockIndex E ((B).index j ⟨0, hd⟩) →
        blockMap B B w.symm i < blockMap B B w.symm j := by
  subst hC
  intro i j hij hE
  exact hord hij hE

/-- **Block order of profiles of an induction from an intermediate Levi.** Let `A` be an
admissible representation of the covered Levi `M̃_J ⊇ M̃_I` whose Jacquet module along `M̃_I`
maps nontrivially only to the `e₀`-conjugate of the cuspidal `τ` among the block conjugates.
If the induction of `A` to the whole cover has the profile `e`, then `e⁻¹ ∘ e₀` preserves the
order of the fine blocks inside each block of `J`. -/
theorem HasKPUniformProfile.blockOrder
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; τ.IsIrreducible) (hc : IsKPStandardCuspidal σ D hn I τ)
    {J : Finset (Fin (m * d - 1))} (hIJ : I ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hA : letI := D.topology; A.IsAdmissible) (e₀ : Equiv.Perm (Fin m))
    (hAJ : ∀ e' : Equiv.Perm (Fin m),
      (letI := D.topology
        ∃ g : (kpLeviJacquet.{u, u} σ D hn hIJ).obj A ⟶
          (conjugationFunctor (kpUniformPermutationLift hd σ e')
            (kpUniformPermutationLift_normalizes_standard hd σ e')).obj τ, g ≠ 0) → e' = e₀)
    {e : Equiv.Perm (Fin m)}
    (h : HasKPUniformProfile hd σ D hn τ
      (letI := D.topology; (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ J)).obj A) e) :
    ∀ {i j : Fin m}, i < j →
      blockIndex (kpRootShape (m * d) J) ((B).index i ⟨0, hd⟩) =
        blockIndex (kpRootShape (m * d) J) ((B).index j ⟨0, hd⟩) →
      e.symm (e₀ i) < e.symm (e₀ j) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let a := kpUniformPermutationLift hd σ e
  let ha := kpUniformPermutationLift_normalizes_standard hd σ e
  let τ' := (conjugationFunctor a ha).obj τ
  have hirr' : τ'.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff a ha τ).2 hirr
  have hc' : IsKPStandardCuspidal σ D hn I τ' :=
    IsKPStandardCuspidal.of_conjugate σ D hn kpLeviParabolicGeometry kpLeviParabolicStages
      kpLeviCuspidalGeometricLemma (Finset.subset_univ I) (Finset.subset_univ I) τ τ' hc a
      (by rw [kpStandardLevi_univ]; exact Subgroup.mem_top _) ⟨_, projection_kpUniformPermutationLift hd σ e⟩ ha
      ⟨Iso.refl _⟩
  obtain ⟨f, hf⟩ := (hasKPUniformProfile_iff_exists_hom τ _ e).1 h
  obtain ⟨w, hw, g, hg⟩ := exists_kpLeviJacquet_map_ne_zero_of_induced_map σ D hn
    kpLeviCuspidalTheory (Finset.subset_univ I) (Finset.subset_univ J) A hA τ' hirr' hc' f hf
  have hshape : kpRootShape (m * d) I = B := kpRootShape_leviRootSubsetEquiv _ _
  obtain ⟨hroots, -, hord⟩ := kpUniformConjugateRoots_order
    (uniform_size_of_eq (hd := hd) _ hshape) w.2.1 hw
  have hord' := uniform_order_of_eq (hd := hd) _ hshape _ w.val hord
  let x := kpPermutationLift σ w.val
  obtain ⟨hx, g', hg'⟩ := exists_hom_of_roots_eq hroots hIJ (conjugateRoots_subset hw) A τ' x
    (kpLeviRepresentative_conjugation σ w hw) g hg
  obtain ⟨e', he'⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ x
    ⟨w.val, projection_kpPermutationLift σ w.val⟩ hx
  let E := (conjugationFunctorObjIsoOfInvMulMem hx
      (kpUniformPermutationLift_normalizes_standard hd σ e') he' τ').symm ≪≫
    kpUniformConjCompIso (hd := hd) (D := D) e' e τ
  have hee : e * e' = e₀ := hAJ _ ⟨g' ≫ E.hom, comp_iso_ne_zero g' hg' E⟩
  -- the block map of `w⁻¹` is `e'`
  have hmem : ∀ y : Fin (m * d),
      blockIndex B (w.val.symm ((B).blockPermutation e' y)) = blockIndex B y := by
    have h1 := he'
    rw [kpStandardLevi_uniform_eq] at h1
    change projection σ (x⁻¹ * kpUniformPermutationLift hd σ e') ∈ (B).leviSubgroup F at h1
    rw [map_mul, map_inv, projection_kpPermutationLift, projection_kpUniformPermutationLift,
      ← map_inv, ← map_mul, CuspidalSupport.permutation_mem_levi_iff] at h1
    exact h1
  have hbm : ∀ i : Fin m, blockMap B B w.val.symm i = e' i := by
    intro i
    change blockIndex B (w.val.symm ((B).index i ⟨0, (B).positive i⟩)) = e' i
    have h2 := hmem (((B).blockPermutation e').symm ((B).index i ⟨0, (B).positive i⟩))
    rw [Equiv.apply_symm_apply, uniform_blockIndex_perm_symm] at h2
    exact h2.trans (congrArg e' (blockIndex_index B i _))
  have he'eq : e' = e.symm * e₀ := by
    rw [← hee, ← mul_assoc]
    ext x
    simp
  intro i j hij hJ
  have := hord' i j hij hJ
  rw [hbm, hbm, he'eq] at this
  exact this

end Shuffle

end Langlands.KazhdanPatterson
