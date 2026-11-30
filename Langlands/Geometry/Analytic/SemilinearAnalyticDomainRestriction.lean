import Langlands.Geometry.Analytic.QuasiEtaleOverMorphismReduction
import Langlands.Geometry.Analytic.GroundFieldExtensionAnalyticDomains
import Langlands.Geometry.Analytic.LocalizedGroundFieldSaturationComparison
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeRestriction

/-! # Restriction of semilinear automorphisms to analytic domains -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u v w z

namespace Langlands.Analytic.SaturatedAtlasPresentation

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : LocalizedCategory.{u, v, w} (K := K)} {j : A ⟶ B}

/-- An analytic isomorphism carries a domain embedding to a domain embedding
of its target, with the image domain supplied by the inverse-image API. -/
theorem IsAnalyticDomainEmbedding.comp_iso (hj : IsAnalyticDomainEmbedding j) (e : B ≅ C) :
    IsAnalyticDomainEmbedding (j ≫ e.hom) := by
  obtain ⟨D, b, rfl⟩ := hj
  refine ⟨domainPreimage e.inv D, b ≪≫ domainImageIso e D, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, domainImageIso_hom_inclusion]

/-- A map with point image in the domain of an analytic-domain embedding
factors through that embedding. -/
theorem IsAnalyticDomainEmbedding.exists_lift (hj : IsAnalyticDomainEmbedding j) (f : C ⟶ B)
    (hf : ∀ x, localizedSpaceFunctor.map f x ∈ range (localizedSpaceFunctor.map j)) :
    ∃ g : C ⟶ A, g ≫ j = f := by
  obtain ⟨D, e, rfl⟩ := hj
  have h (x : localizedSpaceFunctor.obj C) : localizedSpaceFunctor.map f x ∈ D.carrier := by
    obtain ⟨y, hy⟩ := hf x
    rw [Functor.map_comp] at hy
    change localizedSpaceFunctor.map (domainι B D) (localizedSpaceFunctor.map e.hom y) = _ at hy
    rw [domainι_apply] at hy
    exact hy ▸ (localizedSpaceFunctor.map e.hom y).property
  obtain ⟨g, hg⟩ := exists_localizedDomainLift D f h
  refine ⟨g ≫ e.inv, ?_⟩
  change (g ≫ e.inv) ≫ e.hom ≫ (presentationOf B).localizedDomainInclusion D = f
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hg

end Langlands.Analytic.SaturatedAtlasPresentation

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizedSaturationFunctor)
open SaturatedAtlasPresentation (IsAnalyticDomainEmbedding)

variable {K L : CompleteUltrametricField.{u}} {A B : K.CompatibleAnalyticCategory.{u, v}}
  {j : A ⟶ B} (hj : IsAnalyticDomainEmbedding (localizedSaturationFunctor.map j))

include hj in
private theorem analyticDomainEmbedding_scalarExtension (e : K ⟶ L) :
    IsAnalyticDomainEmbedding
      (localizedSaturationFunctor.map ((localizedExtend e).map j)) := by
  let := e.normedAlgebra
  let R := localizedSaturationFunctor (K := L.carrier)
  let t := (AffinoidAtlasPresentation.GroundFieldExtension.localizedFunctor K L).map
    (localizedSaturationFunctor.map j)
  let b := localizedSaturationExtendIso e
  have h : t ≫ (b.app B).hom =
      (b.app A).hom ≫ R.map ((localizedExtend e).map j) := b.hom.naturality j
  have he :
      R.map ((localizedExtend e).map j) = (b.app A).inv ≫ t ≫ (b.app B).hom := by
    rw [h, Iso.inv_hom_id_assoc]
  rw [he]
  have ht : IsAnalyticDomainEmbedding t :=
    AffinoidAtlasPresentation.GroundFieldExtension.isAnalyticDomainEmbedding_localizedFunctor_map
      K L hj
  exact (ht.comp_iso (b.app B)).iso_comp (b.app A).symm

include hj in
private theorem mono_scalarExtension (e : K ⟶ L) : Mono ((localizedExtend e).map j) :=
  (localizedSaturationFunctor (K := L.carrier)).mono_of_mono_map
    (analyticDomainEmbedding_scalarExtension hj e).mono

include hj in
/-- Identity-field analytic-domain inclusions are monic also against
arrows that change the ground field. -/
theorem mono_fixedField_analyticDomainEmbedding :
    Mono ((fixedFieldAnalyticInclusion K).map j) where
  right_cancellation {Z} f g h := by
    obtain ⟨e, f⟩ := f
    obtain ⟨e', g⟩ := g
    change Z.space ⟶ (localizedExtend e.unop).obj A at f
    change Z.space ⟶ (localizedExtend e'.unop).obj A at g
    have hfg := (homMk_comp_fixedField e.unop f j).symm.trans
      (h.trans (homMk_comp_fixedField e'.unop g j))
    have he : e = e' := congrArg (fun a : Z ⟶ withField K B => a.base) hfg
    subst e'
    have ha := ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hfg).2
    change f ≫ (localizedExtend e.unop).map j =
      (g ≫ (localizedExtend e.unop).map j) ≫ eqToHom _ at ha
    have := mono_scalarExtension hj e.unop
    have hfg' : f = g := by simpa only [eqToHom_refl, Category.comp_id, cancel_mono] using ha
    cases hfg'
    rfl

private theorem scalarProjection_bijective (e : K ⟶ L) [IsIso e]
    (T : K.CompatibleAnalyticCategory.{u, v}) :
    Function.Bijective ((localizedExtendProjection e).app T) := by
  let p := scalarExtensionIso (withField K T) e
  have hp : underlyingSpaceFunctor.map p.hom = (localizedExtendProjection e).app T := by
    change L.underlyingSpace.map (𝟙 ((localizedExtend e).obj T)) ≫
      (localizedExtendProjection e).app T = _
    rw [L.underlyingSpace.map_id, Category.id_comp]
  rw [← hp]
  exact (TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso p)).bijective

private theorem range_groundFieldExtension (e : K ⟶ L) [IsIso e] :
    range (L.underlyingSpace.map ((localizedExtend e).map j)) =
      (localizedExtendProjection e).app B ⁻¹' range (K.underlyingSpace.map j) := by
  let p := localizedExtendProjection e
  have h (x : L.underlyingSpace.obj ((localizedExtend e).obj A)) :
      p.app B (L.underlyingSpace.map ((localizedExtend e).map j) x) =
        K.underlyingSpace.map j (p.app A x) :=
    congrArg (fun f : _ ⟶ K.underlyingSpace.obj B => f x) (p.naturality j)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p.app A x, (h x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (scalarProjection_bijective e A).surjective x
    exact ⟨z, (scalarProjection_bijective e B).injective ((h z).trans (hz ▸ hx))⟩

include hj in
/-- An arrow over a field isomorphism factors through an analytic domain
when its point image is contained in the domain. -/
theorem exists_semilinearDomainLift {Z : L.CompatibleAnalyticCategory.{u, v}}
    (f : withField L Z ⟶ withField K B) [IsIso (fieldMap f)]
    (hf : ∀ x, underlyingMap f x ∈ range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    ∃ g : withField L Z ⟶ withField K A,
      fieldMap g = fieldMap f ∧ g ≫ (fixedFieldAnalyticInclusion K).map j = f := by
  let e := fieldMap f
  let R := localizedSaturationFunctor (K := L.carrier)
  have h (x : L.underlyingSpace.obj Z) : L.underlyingSpace.map (analyticMap f) x ∈
      range (L.underlyingSpace.map ((localizedExtend e).map j)) := by
    rw [range_groundFieldExtension e]
    change underlyingMap f x ∈ range (K.underlyingSpace.map j)
    rw [← underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion]
    exact hf x
  have hu {C T : L.CompatibleAnalyticCategory.{u, v}} (a : C ⟶ T) :
      SaturatedAtlasPresentation.localizedSpaceFunctor.map (R.map a) = L.underlyingSpace.map a :=
    Functor.congr_hom CompatibleAtlasPresentation.localizedSaturationFunctor_spaceFunctor a
  obtain ⟨b, hb⟩ := (analyticDomainEmbedding_scalarExtension hj e).exists_lift (R.map (analyticMap f))
    (fun x => by rw [hu, hu]; exact h x)
  have hb' : R.preimage b ≫ (localizedExtend e).map j = analyticMap f := by
    apply R.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact hb
  refine ⟨homMk e (R.preimage b), rfl, ?_⟩
  rw [homMk_comp_fixedField, hb']
  rfl

variable (σ : Aut (withField.{u, v} K B))

include hj in
/-- A semilinear automorphism preserving an actual analytic domain has a
restriction commuting with the inclusion. -/
theorem exists_analyticDomainRestriction
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)) =
      range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    ∃ a : Aut (withField K A), a.asIso.hom ≫ (fixedFieldAnalyticInclusion K).map j =
      (fixedFieldAnalyticInclusion K).map j ≫ σ.asIso.hom := by
  let i := (fixedFieldAnalyticInclusion K).map j
  have hm : Mono i := mono_fixedField_analyticDomainEmbedding hj
  have lift (a : withField.{u, v} K B ⟶ withField.{u, v} K B) [IsIso a]
      (ha : MapsTo (underlyingMap a) (range (underlyingMap i)) (range (underlyingMap i))) :
      ∃ b : withField K A ⟶ withField K A, b ≫ i = i ≫ a := by
    have : IsIso (fieldMap a) := inferInstanceAs (IsIso (fieldProjection.map a).unop)
    have hi : IsIso (fieldMap (i ≫ a)) := by
      rw [fieldMap_comp]
      change IsIso (fieldMap a ≫ 𝟙 K)
      infer_instance
    have hp (x : underlyingSpaceFunctor.obj (withField K A)) :
        underlyingMap (i ≫ a) x ∈ range (underlyingMap i) := by
      change (underlyingSpaceFunctor.map (i ≫ a)) x ∈ _
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      exact ha (mem_range_self x)
    obtain ⟨b, _, hb⟩ := exists_semilinearDomainLift hj (i ≫ a) hp
    exact ⟨b, hb⟩
  obtain ⟨a, ha⟩ := lift σ.asIso.hom (fun _ hx => hσ ▸ mem_image_of_mem _ hx)
  obtain ⟨b, hb⟩ := lift σ.asIso.inv (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hσ.symm ▸ hx
    let e := TopCat.homeoOfIso (underlyingSpaceFunctor.mapIso σ.asIso)
    change e.symm (e y) ∈ range (underlyingMap i)
    simpa only [Homeomorph.symm_apply_apply] using hy)
  refine ⟨Aut.of ⟨a, b, ?_, ?_⟩, ha⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hb, ← Category.assoc a i, ha, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply (cancel_mono i).mp
    rw [Category.assoc, ha, ← Category.assoc b i, hb, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- The restriction of a semilinear automorphism to its invariant domain. -/
def analyticDomainRestriction
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)) =
      range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    Aut (withField K A) :=
  (exists_analyticDomainRestriction hj σ hσ).choose

theorem analyticDomainRestriction_comm
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)) =
      range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    (analyticDomainRestriction hj σ hσ).asIso.hom ≫ (fixedFieldAnalyticInclusion K).map j =
      (fixedFieldAnalyticInclusion K).map j ≫ σ.asIso.hom :=
  (exists_analyticDomainRestriction hj σ hσ).choose_spec

theorem fieldMap_analyticDomainRestriction
    (hσ : underlyingMap σ.asIso.hom '' range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)) =
      range (underlyingMap ((fixedFieldAnalyticInclusion K).map j))) :
    fieldMap (analyticDomainRestriction hj σ hσ).asIso.hom = fieldMap σ.asIso.hom := by
  have h := congrArg fieldMap (analyticDomainRestriction_comm hj σ hσ)
  rw [fieldMap_comp, fieldMap_comp] at h
  change 𝟙 K ≫ _ = _ ≫ 𝟙 K at h
  simpa only [Category.id_comp, Category.comp_id] using h

variable {G : Type z} [Group G] (ρ : G →* Aut (withField.{u, v} K B))
  (hρ : ∀ g : G, underlyingMap (ρ g).asIso.hom '' range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)) =
    range (underlyingMap ((fixedFieldAnalyticInclusion K).map j)))

/-- An action preserving an analytic domain induces an action on its
actual varying-field domain object. -/
def invariantAnalyticDomainAction : G →* Aut (withField.{u, v} K A) := by
  let i := (fixedFieldAnalyticInclusion K).map j
  have := mono_fixedField_analyticDomainEmbedding hj
  let a (g : G) := analyticDomainRestriction hj (ρ g) (hρ g)
  have ha (g : G) : (a g).asIso.hom ≫ i = i ≫ (ρ g).asIso.hom :=
    analyticDomainRestriction_comm hj (ρ g) (hρ g)
  refine
    { toFun := a
      map_one' := Aut.ext (Iso.ext ((cancel_mono i).mp ?_))
      map_mul' := fun g h => Aut.ext (Iso.ext ((cancel_mono i).mp ?_)) }
  · rw [ha, map_one]
    change i ≫ 𝟙 _ = 𝟙 _ ≫ i
    simp only [Category.comp_id, Category.id_comp]
  · change (a (g * h)).asIso.hom ≫ i = ((a h).asIso.hom ≫ (a g).asIso.hom) ≫ i
    rw [ha, Category.assoc, ha, ← Category.assoc (a h).asIso.hom, ha, Category.assoc, map_mul]
    rfl

theorem invariantAnalyticDomainAction_comm (g : G) :
    (invariantAnalyticDomainAction hj ρ hρ g).asIso.hom ≫ (fixedFieldAnalyticInclusion K).map j =
      (fixedFieldAnalyticInclusion K).map j ≫ (ρ g).asIso.hom :=
  analyticDomainRestriction_comm hj (ρ g) (hρ g)

end Langlands.Analytic.SpaceOverField
