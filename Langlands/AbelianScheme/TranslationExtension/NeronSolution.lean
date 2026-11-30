import Langlands.AbelianScheme.TranslationExtensionModelOfOmegaMinimalOpen
import Langlands.AbelianScheme.TranslationExtension.GroupLaw
import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
import Langlands.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension
import Langlands.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Solutions of the birational group law are Néron models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.TranslationExtension

open Langlands.AlgebraicGeometry

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {B : AbelianScheme (Spec (CommRingCat.of K))} {X : Over (Spec (CommRingCat.of R))}
  {e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj X}
  {m : BirationalGroupLaw X.hom}

section Embedding

variable (σ : m.Solution) (hσ : σ.domain = ⊤)

/-- The inclusion of `X` into the domain of a solution whose domain is all of `X`. -/
def toDomain : X.left ⟶ σ.domain.toScheme :=
  IsOpenImmersion.lift σ.domain.ι (𝟙 X.left) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, hσ]
    trivial)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma toDomain_ι : toDomain σ hσ ≫ σ.domain.ι = 𝟙 X.left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The open immersion of `X` into the group scheme of a solution with domain all of `X`. -/
def emb : X.left ⟶ σ.group.X.left := toDomain σ hσ ≫ σ.embedding

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma emb_comp : emb σ hσ ≫ σ.group.X.hom = X.hom := by
  rw [emb, Category.assoc, σ.embedding_comp, toDomain_ι_assoc]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
instance isOpenImmersion_emb : IsOpenImmersion (emb σ hσ) := by
  have : IsOpenImmersion (toDomain σ hσ) := by
    have : IsOpenImmersion (toDomain σ hσ ≫ σ.domain.ι) := by
      rw [toDomain_ι]; infer_instance
    exact IsOpenImmersion.of_comp _ σ.domain.ι
  have := σ.isOpenImmersion_embedding
  rw [emb]; infer_instance

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma toDomain_ι_apply (d : σ.domain.toScheme) : toDomain σ hσ (σ.domain.ι d) = d := by
  apply σ.domain.ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, toDomain_ι]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma range_emb : Set.range (emb σ hσ).base = Set.range σ.embedding.base := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨toDomain σ hσ x, by rw [emb, Scheme.Hom.comp_apply]⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨σ.domain.ι d, by rw [emb, Scheme.Hom.comp_apply, toDomain_ι_apply]⟩

end Embedding

section GenericFibre

variable (e) (σ : m.Solution) (hσ : σ.domain = ⊤)

include e in
/-- Every point of the group scheme of the solution over the generic point of `Spec R` lies in
the image of `X`: the image of the generic fibre of `X` is closed, because that fibre is proper,
and it is dense in the generic fibre of the group. -/
theorem mem_range_emb_of_ne {p : σ.group.X.left}
    (hp : σ.group.X.hom.base p ≠ IsLocalRing.closedPoint R) :
    p ∈ Set.range (emb σ hσ).base := by
  have := σ.isSeparated
  obtain ⟨q, hq, hgq, hqp⟩ := σ.embedding_dense p
  rw [← range_emb σ hσ] at hq
  obtain ⟨x, rfl⟩ := hq
  have hrG := IsOpenImmersion.range_pullbackFst (specGenericFibreInclusion R K) σ.group.X.hom
  have hrX := IsOpenImmersion.range_pullbackFst (specGenericFibreInclusion R K) X.hom
  obtain ⟨pK, hpK⟩ : p ∈ Set.range (pullback.fst σ.group.X.hom
      (specGenericFibreInclusion R K)).base := by
    rw [hrG]
    exact WeakNeronLifting.mem_range_of_ne_closedPoint R K _ hp
  have hxne : X.hom.base x ≠ IsLocalRing.closedPoint R := by
    rw [← emb_comp σ hσ, Scheme.Hom.comp_apply, hgq]; exact hp
  obtain ⟨xK, hxK⟩ : x ∈ Set.range (pullback.fst X.hom (specGenericFibreInclusion R K)).base := by
    rw [hrX]
    exact WeakNeronLifting.mem_range_of_ne_closedPoint R K _ hxne
  obtain ⟨qK, hqK⟩ : emb σ hσ x ∈ Set.range (pullback.fst σ.group.X.hom
      (specGenericFibreInclusion R K)).base := by
    rw [hrG]
    exact WeakNeronLifting.mem_range_of_ne_closedPoint R K _ (by rw [hgq]; exact hp)
  let ιK : pullback X.hom (specGenericFibreInclusion R K) ⟶
      pullback σ.group.X.hom (specGenericFibreInclusion R K) :=
    pullback.map _ _ _ _ (emb σ hσ) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hιK_fst : ιK ≫ pullback.fst σ.group.X.hom (specGenericFibreInclusion R K) =
      pullback.fst X.hom (specGenericFibreInclusion R K) ≫ emb σ hσ :=
    pullback.lift_fst _ _ _
  have hιK_snd : ιK ≫ pullback.snd σ.group.X.hom (specGenericFibreInclusion R K) =
      pullback.snd X.hom (specGenericFibreInclusion R K) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hproperX : IsProper (pullback.snd X.hom (specGenericFibreInclusion R K)) := by
    have h : e.inv.left ≫ B.X.hom = pullback.snd X.hom (specGenericFibreInclusion R K) :=
      Over.w e.inv
    rw [← h]
    infer_instance
  have : IsProper (ιK ≫ pullback.snd σ.group.X.hom (specGenericFibreInclusion R K)) := by
    rw [hιK_snd]; exact hproperX
  have : IsProper ιK := IsProper.of_comp ιK (pullback.snd σ.group.X.hom _)
  have hclosed : IsClosed (Set.range ιK.base) := ιK.isClosedMap.isClosed_range
  have hιxK : ιK xK = qK := by
    apply (pullback.fst σ.group.X.hom (specGenericFibreInclusion R K)).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hιK_fst, Scheme.Hom.comp_apply, hxK, hqK]
  have hspec : qK ⤳ pK := by
    rw [← (pullback.fst σ.group.X.hom
      (specGenericFibreInclusion R K)).isOpenEmbedding.toIsInducing.specializes_iff, hqK, hpK]
    exact hqp
  obtain ⟨xK', hxK'⟩ := hspec.mem_closed hclosed ⟨xK, hιxK⟩
  refine ⟨pullback.fst X.hom (specGenericFibreInclusion R K) xK', ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hιK_fst, Scheme.Hom.comp_apply, hxK', hpK]

end GenericFibre

section Components

/-- Good points are reflected by injective morphisms over `Spec R`. -/
theorem isGood_of_map {T T' : Scheme.{u}} {p : T ⟶ Spec (CommRingCat.of R)}
    {p' : T' ⟶ Spec (CommRingCat.of R)} (φ : T' ⟶ T) (hφ : φ ≫ p = p')
    (hinj : Function.Injective φ.base) {x : T'} (hx : IsGood p (φ x)) : IsGood p' x := by
  have hφx : ∀ z, p.base (φ z) = p'.base z := fun z => by rw [← hφ]; rfl
  rcases hx with hx | hx
  · exact Or.inl (by rwa [← hφx])
  · refine Or.inr fun y hy hyx => hinj ?_
    exact hx _ (by rw [hφx, hφx, hy]) (hyx.map φ.base.hom.continuous)

/-- An open subset containing every good point meets every irreducible component of the closed
fibre. -/
theorem meets_components_of_isGood {T : Scheme.{u}} {p : T ⟶ Spec (CommRingCat.of R)}
    (V : T.Opens) (hV : ∀ x, IsGood p x → x ∈ V) :
    ∀ C ∈ irreducibleComponents {x : T // p.base x = IsLocalRing.closedPoint R},
      ∃ x ∈ C, x.1 ∈ V := by
  intro C hC
  have hirr : IsIrreducible (Subtype.val '' C) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  have hcl := hirr.closure
  set c := hcl.genericPoint
  have hc : IsGenericPoint c (closure (Subtype.val '' C)) :=
    hcl.isGenericPoint_genericPoint isClosed_closure
  have hclosed : IsClosed {x : T | p.base x = IsLocalRing.closedPoint R} :=
    (IsLocalRing.isClosed_singleton_closedPoint R).preimage p.base.hom.continuous
  have hcmem : p.base c = IsLocalRing.closedPoint R := by
    have : closure (Subtype.val '' C) ⊆ {x : T | p.base x = IsLocalRing.closedPoint R} :=
      closure_minimal (by rintro _ ⟨z, -, rfl⟩; exact z.2) hclosed
    exact this hc.mem
  have hgood : IsGood p c := by
    refine Or.inr fun y hy hyc => ?_
    have hyF : p.base y = IsLocalRing.closedPoint R := hy.trans hcmem
    let y' : {x : T // p.base x = IsLocalRing.closedPoint R} := ⟨y, hyF⟩
    have hsub : C ⊆ closure {y'} := by
      intro z hz
      rw [← specializes_iff_mem_closure]
      apply (Topology.IsInducing.subtypeVal.specializes_iff).mp
      exact hyc.trans (hc.specializes (subset_closure ⟨z, hz, rfl⟩))
    have hyC : y' ∈ C :=
      hC.2 isIrreducible_singleton.closure hsub (subset_closure (Set.mem_singleton y'))
    have hcy : c ⤳ y := hc.specializes (subset_closure ⟨y', hyC, rfl⟩)
    exact (hyc.antisymm hcy).eq
  obtain ⟨_, hzV, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.mp hc.mem V V.isOpen (hV c hgood)
  exact ⟨z, hz, hzV⟩

end Components

/-- The base change of an open immersion `j : A ⟶ G` over `S` along `t : T ⟶ S` is an open
immersion `T ×_S A ⟶ T ×_S G`. -/
theorem isOpenImmersion_map_snd {S T A G : Scheme.{u}} (t : T ⟶ S) (a : A ⟶ S) (g : G ⟶ S)
    (j : A ⟶ G) [IsOpenImmersion j] (hj : j ≫ g = a) :
    IsOpenImmersion (pullback.map t a t g (𝟙 T) j (𝟙 S) (by simp) (by simp [hj])) := by
  have h1 : pullback.map t a t g (𝟙 T) j (𝟙 S) (by simp) (by simp [hj]) ≫ pullback.fst t g =
      pullback.fst t a :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have h2 : pullback.map t a t g (𝟙 T) j (𝟙 S) (by simp) (by simp [hj]) ≫ pullback.snd t g =
      pullback.snd t a ≫ j :=
    pullback.lift_snd _ _ _
  have h : IsPullback (pullback.map t a t g (𝟙 T) j (𝟙 S) (by simp) (by simp [hj]))
      (pullback.snd t a) (pullback.snd t g) j :=
    IsPullback.of_right (t := IsPullback.of_hasPullback t g)
      (by rw [h1, hj]; exact IsPullback.of_hasPullback t a) h2
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance

section GenericIso

variable (σ : m.Solution) (hσ : σ.domain = ⊤)

variable (K) in
/-- The morphism of generic fibres induced by the embedding of `X` into the group. -/
def embK : pullback X.hom (specGenericFibreInclusion R K) ⟶
    pullback σ.group.X.hom (specGenericFibreInclusion R K) :=
  pullback.map _ _ _ _ (emb σ hσ) (𝟙 _) (𝟙 _) (by simp) (by simp)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma embK_fst : embK K σ hσ ≫ pullback.fst σ.group.X.hom (specGenericFibreInclusion R K) =
    pullback.fst X.hom (specGenericFibreInclusion R K) ≫ emb σ hσ :=
  pullback.lift_fst _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
@[reassoc (attr := simp)]
lemma embK_snd : embK K σ hσ ≫ pullback.snd σ.group.X.hom (specGenericFibreInclusion R K) =
    pullback.snd X.hom (specGenericFibreInclusion R K) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

omit [IsFractionRing R K] in
instance isOpenImmersion_embK : IsOpenImmersion (embK K σ hσ) := by
  have : IsOpenImmersion (embK K σ hσ ≫ pullback.fst σ.group.X.hom
      (specGenericFibreInclusion R K)) := by
    rw [embK_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst σ.group.X.hom (specGenericFibreInclusion R K))

variable (e) in
include e in
theorem isIso_embK : IsIso (embK K σ hσ) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun pK => ?_⟩⟩
  have hp : σ.group.X.hom.base (pullback.fst σ.group.X.hom (specGenericFibreInclusion R K) pK) ≠
      IsLocalRing.closedPoint R := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact OmegaMinimalOpen.specGenericFibreInclusion_base_ne_closedPoint R K _
  obtain ⟨x, hx⟩ := mem_range_emb_of_ne e σ hσ hp
  have hxne : X.hom.base x ≠ IsLocalRing.closedPoint R := by
    rw [← emb_comp σ hσ, Scheme.Hom.comp_apply, hx]; exact hp
  obtain ⟨xK, hxK⟩ : x ∈ Set.range (pullback.fst X.hom (specGenericFibreInclusion R K)).base := by
    rw [IsOpenImmersion.range_pullbackFst]
    exact WeakNeronLifting.mem_range_of_ne_closedPoint R K _ hxne
  refine ⟨xK, ?_⟩
  apply (pullback.fst σ.group.X.hom (specGenericFibreInclusion R K)).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, embK_fst, Scheme.Hom.comp_apply, hxK, hx]

variable (K) in
/-- `embK` as a morphism over `Spec K`. -/
def embKOver : (Over.pullback (specGenericFibreInclusion R K)).obj X ⟶
    (Over.pullback (specGenericFibreInclusion R K)).obj σ.group.X :=
  Over.homMk (embK K σ hσ) (embK_snd σ hσ)

variable (e) in
include e in
theorem isIso_embKOver : IsIso (embKOver K σ hσ) := by
  have := isIso_embK e σ hσ
  have : IsIso ((Over.forget _).map (embKOver K σ hσ)) := by
    change IsIso (embK K σ hσ); infer_instance
  exact isIso_of_reflects_iso _ (Over.forget _)

end GenericIso

section Unit

variable (m) in
/-- The domain of `m` contains the generic fibre of `X ×_R X`. -/
def ContainsGenericFibre : Prop :=
  ∀ p : ↑(pullback X.hom X.hom),
    (pullback.fst X.hom X.hom ≫ X.hom).base p ≠ IsLocalRing.closedPoint R → p ∈ m.domain

variable (e m) in
/-- On points over `Spec K`, the law `m` is the group law of `B`, transported by `e`. -/
def IsGenericLaw : Prop :=
  ∀ (S : Scheme.{u}) (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ m.domain.toScheme)
    (hq : q ≫ m.domain.ι ≫ pullback.fst X.hom X.hom ≫ X.hom =
      k ≫ specGenericFibreInclusion R K),
    bpt e k (q ≫ m.mul) (by rw [Category.assoc, m.mul_comp, hq]) =
      bpt e k (q ≫ m.domain.ι ≫ pullback.fst X.hom X.hom)
          (by simpa only [Category.assoc] using hq) *
        bpt e k (q ≫ m.domain.ι ≫ pullback.snd X.hom X.hom)
          (by
            simp only [Category.assoc]
            rw [← pullback.condition]
            simpa only [Category.assoc] using hq)

variable (σ : m.Solution) (hσ : σ.domain = ⊤)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The left component of the unit of the group of points over `Over.mk s`. -/
lemma one_left {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) :
    (1 : Over.mk s ⟶ σ.group.X).left = s ≫ η[σ.group.X].left := by
  rw [CategoryTheory.Hom.one_def, Over.comp_left]
  congr 1

variable (e) in
/-- A point of `X` over `Spec K` which corresponds to the unit of `B` is mapped to the unit
of the group. -/
theorem emb_eq_unit
    (hdom : ContainsGenericFibre m) (hm : IsGenericLaw e m)
    {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ X.left)
    (hq : q ≫ X.hom = k ≫ specGenericFibreInclusion R K) (h1 : bpt e k q hq = 1) :
    q ≫ emb σ hσ = q ≫ X.hom ≫ η[σ.group.X].left := by
  let pq : S ⟶ pullback X.hom X.hom := pullback.lift q q rfl
  have hpq : Set.range pq.base ⊆ Set.range m.domain.ι.base := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hdom
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, pullback.lift_fst, hq, Scheme.Hom.comp_apply]
    exact OmegaMinimalOpen.specGenericFibreInclusion_base_ne_closedPoint R K _
  let a := IsOpenImmersion.lift m.domain.ι pq hpq
  have ha : a ≫ m.domain.ι = pq := IsOpenImmersion.lift_fac _ _ _
  have ha₁ : a ≫ m.domain.ι ≫ pullback.fst X.hom X.hom = q := by
    rw [reassoc_of% ha, pullback.lift_fst]
  have ha₂ : a ≫ m.domain.ι ≫ pullback.snd X.hom X.hom = q := by
    rw [reassoc_of% ha, pullback.lift_snd]
  have hmul : a ≫ m.mul = q := by
    have hq' : a ≫ m.domain.ι ≫ pullback.fst X.hom X.hom ≫ X.hom =
        k ≫ specGenericFibreInclusion R K := by
      rw [reassoc_of% ha₁, hq]
    have := hm S k a hq'
    rw [bpt_congr e k ha₁ _ hq, bpt_congr e k ha₂ _ hq, h1, mul_one] at this
    exact eq_of_bpt_eq e k _ hq (this.trans h1.symm)
  let x := q ≫ toDomain σ hσ
  have hx : x ≫ σ.domain.ι = q := by simp [x]
  have := σ.mul_eq S a x x x (by rw [ha₁, hx]) (by rw [ha₂, hx]) (by rw [hmul, hx])
  set g : Over.mk (x ≫ σ.domain.ι ≫ X.hom) ⟶ σ.group.X :=
    Over.homMk (x ≫ σ.embedding) (by simp only [Over.mk_hom, Category.assoc, σ.embedding_comp])
    with hg
  have hgg : g = g * g := by
    ext
    rw [CategoryTheory.Hom.mul_def]
    exact this
  have hg1 : g = 1 := by
    have := hgg
    exact (left_eq_mul.mp this)
  have := congrArg Over.Hom.left hg1
  rw [one_left] at this
  simp only [hg, Over.homMk_left] at this
  rw [reassoc_of% hx, Category.assoc] at this
  simpa [emb, x] using this

end Unit

section Neron

open GoodReductionJacobian

variable (σ : m.Solution) (hσ : σ.domain = ⊤)

include hσ in
/-- The generic fibre restriction to the group of a solution with domain all of `X` is
surjective for smooth `R`-schemes. -/
theorem genericFibreRestrict_surjective (hTE : TranslationExtensionProperty R K B X e)
    (hdom : ContainsGenericFibre m) (hm : IsGenericLaw e m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] :
    Function.Surjective (genericFibreRestrict R K σ.group.X.hom t) := by
  intro v
  have := isIso_embKOver e σ hσ
  have : Smooth σ.group.X.hom := σ.smooth
  have : IsSeparated σ.group.X.hom := σ.isSeparated
  -- the morphism `T_K ⟶ B` given by `v`
  let vO : (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk t) ⟶
      (Over.pullback (specGenericFibreInclusion R K)).obj σ.group.X := Over.homMk v.1 v.2
  let a := vO ≫ inv (embKOver K σ hσ) ≫ e.inv
  obtain ⟨V'', tt, h1, h2, -, h4⟩ := hTE T t inferInstance a
  -- the open immersion `T ×_R X ⟶ T ×_R G`
  let J := pullback.map t X.hom t σ.group.X.hom (𝟙 T) (emb σ hσ) (𝟙 _) (by simp)
    (by simp [emb_comp])
  have hJ : IsOpenImmersion J :=
    isOpenImmersion_map_snd t X.hom σ.group.X.hom (emb σ hσ) (emb_comp σ hσ)
  have hJfst : J ≫ pullback.fst t σ.group.X.hom = pullback.fst t X.hom :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hJsnd : J ≫ pullback.snd t σ.group.X.hom = pullback.snd t X.hom ≫ emb σ hσ :=
    pullback.lift_snd _ _ _
  let V : (pullback t σ.group.X.hom).Opens := (V''.ι ≫ J).opensRange
  let ρ : V.toScheme ⟶ V''.toScheme := IsOpenImmersion.lift (V''.ι ≫ J) V.ι (by simp [V])
  have hρ : ρ ≫ V''.ι ≫ J = V.ι := IsOpenImmersion.lift_fac _ _ _
  let tY := pullback.fst t σ.group.X.hom ≫ t
  have hgood : ∀ y, IsGood tY y → y ∈ V := by
    intro y hy
    have hsnd : IsGood σ.group.X.hom (pullback.snd t σ.group.X.hom y) :=
      isGood_map_of_flat (pullback.snd t σ.group.X.hom) pullback.condition.symm hy
    have hrange : pullback.snd t σ.group.X.hom y ∈ Set.range (emb σ hσ).base := by
      rcases hsnd with h | h
      · exact mem_range_emb_of_ne e σ hσ h
      · obtain ⟨g', hg', hfg', hg'y⟩ := σ.embedding_dense (pullback.snd t σ.group.X.hom y)
        rw [h g' hfg' hg'y] at hg'
        rwa [range_emb σ hσ]
    obtain ⟨w, hw⟩ : y ∈ Set.range J.base := by
      rw [Scheme.Pullback.range_map]
      exact ⟨⟨pullback.fst t σ.group.X.hom y, rfl⟩, hrange⟩
    have hwgood : IsGood (pullback.fst t X.hom ≫ t) w :=
      isGood_of_map J (by rw [← Category.assoc, hJfst]) J.isOpenEmbedding.injective
        (by rw [hw]; exact hy)
    have hwV : w ∈ V'' := isGood_mem_of_components V'' h1 h2 hwgood
    rw [← hw]
    exact ⟨⟨w, hwV⟩, rfl⟩
  have hVη : ∀ y, tY.base y ≠ IsLocalRing.closedPoint R → y ∈ V := fun y hy =>
    hgood y (Or.inl hy)
  have hVs := meets_components_of_isGood V hgood
  let vv : SchemeHomOver (V.ι ≫ tY) σ.group.X.hom :=
    ⟨ρ ≫ tt.1 ≫ emb σ hσ, by
      rw [← hρ]
      simp only [tY, Category.assoc, emb_comp, tt.2, reassoc_of% hJfst]⟩
  let : GrpObj (Over.mk σ.group.X.hom) := inferInstanceAs (GrpObj σ.group.X)
  let Gl := relativeGroupLawOfGrpObj R σ.group.X.hom
  obtain ⟨W, d, hd⟩ :=
    RelativeGroupLaw.exists_opens_diagonal_difference_extension R Gl tY V hVη hVs vv
  obtain ⟨φ', hφ'⟩ :=
    RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R Gl tY V hVη hVs vv
      W d hd
  -- the unit section `T ⟶ T ×_R G`
  have hη : η[σ.group.X].left ≫ σ.group.X.hom = 𝟙 _ := by
    simp
  let sec : T ⟶ pullback t σ.group.X.hom :=
    pullback.lift (𝟙 T) (t ≫ η[σ.group.X].left) (by rw [Category.assoc, hη]; simp)
  refine ⟨⟨sec ≫ φ'.1, by rw [Category.assoc, φ'.2]; simp [sec, tY]⟩, ?_⟩
  apply Subtype.ext
  apply pullback.hom_ext
  swap
  · simp only [genericFibreRestrict, pullback.lift_snd]
    exact v.2.symm
  simp only [genericFibreRestrict, pullback.lift_fst]
  have hsec_tY : sec ≫ tY = t := by simp [sec, tY]
  have hr : Set.range (pullback.fst t (specGenericFibreInclusion R K) ≫ sec).base ⊆
      Set.range V.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hVη
    rw [← Scheme.Hom.comp_apply, Category.assoc, hsec_tY, pullback.condition,
      Scheme.Hom.comp_apply]
    exact OmegaMinimalOpen.specGenericFibreInclusion_base_ne_closedPoint R K _
  let r := IsOpenImmersion.lift V.ι (pullback.fst t (specGenericFibreInclusion R K) ≫ sec) hr
  have hr' : r ≫ V.ι = pullback.fst t (specGenericFibreInclusion R K) ≫ sec :=
    IsOpenImmersion.lift_fac _ _ _
  let q := r ≫ ρ
  have hq : q ≫ V''.ι ≫ J = pullback.fst t (specGenericFibreInclusion R K) ≫ sec := by
    simp only [q, Category.assoc, hρ, hr']
  have hq1 : q ≫ V''.ι ≫ pullback.fst t X.hom = pullback.fst t (specGenericFibreInclusion R K) := by
    rw [← hJfst, reassoc_of% hq]
    simp [sec]
  have hq2 : q ≫ V''.ι ≫ pullback.snd t X.hom ≫ emb σ hσ =
      pullback.fst t (specGenericFibreInclusion R K) ≫ t ≫ η[σ.group.X].left := by
    rw [← hJsnd, reassoc_of% hq]
    simp [sec]
  let xq := q ≫ V''.ι ≫ pullback.snd t X.hom
  have hxq : xq ≫ X.hom =
      pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K := by
    simp only [xq, Category.assoc]
    rw [← pullback.condition, reassoc_of% hq1, pullback.condition]
  -- the point of `X` corresponding to the unit of `B`
  let P : Over.mk (pullback.snd t (specGenericFibreInclusion R K)) ⟶
      (Over.pullback (specGenericFibreInclusion R K)).obj X :=
    (1 : Over.mk (pullback.snd t (specGenericFibreInclusion R K)) ⟶ B.X) ≫ e.hom
  let x₀ := P.left ≫ pullback.fst X.hom (specGenericFibreInclusion R K)
  have hx₀ : x₀ ≫ X.hom =
      pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K := by
    have hP : P.left ≫ pullback.snd X.hom (specGenericFibreInclusion R K) =
        pullback.snd t (specGenericFibreInclusion R K) := Over.w P
    simp only [x₀, Category.assoc]
    rw [pullback.condition, reassoc_of% hP]
  have hb₀ : bpt e (pullback.snd t (specGenericFibreInclusion R K)) x₀ hx₀ = 1 := by
    change kpt X _ x₀ hx₀ ≫ e.inv = 1
    rw [show kpt X _ x₀ hx₀ = P from (eq_kpt X P).symm]
    simp only [P, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu₀ := emb_eq_unit e σ hσ hdom hm (pullback.snd t (specGenericFibreInclusion R K)) x₀ hx₀
    hb₀
  have hxq₀ : xq = x₀ := by
    rw [← cancel_mono (emb σ hσ), hu₀, reassoc_of% hx₀]
    simp only [xq, Category.assoc]
    rw [hq2, ← Category.assoc (pullback.fst t (specGenericFibreInclusion R K)) t,
      pullback.condition, Category.assoc]
  have hbq : bpt e (pullback.snd t (specGenericFibreInclusion R K)) xq hxq = 1 := by
    rw [bpt_congr e _ hxq₀ hxq hx₀, hb₀]
  -- the generic formula of the translation at `(z, x₀)`
  have hp : q ≫ V''.ι ≫ pullback.fst t X.hom ≫ t =
      pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K := by
    rw [reassoc_of% hq1, pullback.condition]
  have h4' : q ≫ tt.1 =
      (lift (kpt (Over.mk t) (pullback.snd t (specGenericFibreInclusion R K))
          (q ≫ V''.ι ≫ pullback.fst t X.hom) (by simpa only [Over.mk_hom, Category.assoc] using hp) ≫ a)
        (bpt e (pullback.snd t (specGenericFibreInclusion R K)) xq hxq) ≫ μ[B.X] ≫ e.hom).left ≫
        pullback.fst X.hom (specGenericFibreInclusion R K) :=
    h4 _ _ q hp
  rw [hbq, show ∀ (Q : Over.mk (pullback.snd t (specGenericFibreInclusion R K)) ⟶ B.X),
      lift Q 1 ≫ μ[B.X] ≫ e.hom = Q ≫ e.hom from fun Q => by
        rw [← Category.assoc, ← CategoryTheory.Hom.mul_def, mul_one]] at h4'
  have hE : (inv (embKOver K σ hσ)).left ≫ embK K σ hσ = 𝟙 _ := by
    rw [show embK K σ hσ = (embKOver K σ hσ).left from rfl, ← Over.comp_left,
      IsIso.inv_hom_id, Over.id_left]
  have key : ∀ (P' : Over.mk (pullback.snd t (specGenericFibreInclusion R K)) ⟶
      (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk t)), P'.left = 𝟙 _ →
      ((P' ≫ a) ≫ e.hom).left ≫ pullback.fst X.hom (specGenericFibreInclusion R K) ≫
        emb σ hσ = v.1 ≫ pullback.fst σ.group.X.hom (specGenericFibreInclusion R K) := by
    intro P' hP'
    rw [← embK_fst, Category.assoc, show a ≫ e.hom = vO ≫ inv (embKOver K σ hσ) by
      simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id]]
    simp only [Over.comp_left, Category.assoc, hP', Category.id_comp]
    rw [reassoc_of% hE]
    rfl
  have hk : (kpt (Over.mk t) (pullback.snd t (specGenericFibreInclusion R K))
      (q ≫ V''.ι ≫ pullback.fst t X.hom) (by simpa only [Over.mk_hom, Category.assoc] using hp)).left =
      𝟙 _ := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (hq1.trans (Category.id_comp _).symm)
    · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
  rw [← reassoc_of% hr', hφ']
  rw [show r ≫ vv.1 = q ≫ tt.1 ≫ emb σ hσ by simp only [vv, q, Category.assoc], reassoc_of% h4']
  exact key _ hk

include hσ in
/-- The group of a solution with domain all of `X` has the Néron mapping property. -/
theorem neronModelPropertyBundle (hTE : TranslationExtensionProperty R K B X e)
    (hdom : ContainsGenericFibre m) (hm : IsGenericLaw e m) :
    NeronModelPropertyBundle R K σ.group.X.hom where
  smooth := σ.smooth
  separated := σ.isSeparated
  locallyOfFiniteType := σ.locallyOfFiniteType
  quasiCompact := σ.quasiCompact
  neronMapping T t ht := by
    have := σ.isSeparated
    have : Smooth t := ht
    exact ⟨genericFibreRestrict_injective_of_flat_of_isSeparated R K _ t,
      genericFibreRestrict_surjective σ hσ hTE hdom hm t⟩

end Neron

/-- A smooth separated model with the translation extension property carries a birational
group law, defined on the whole generic fibre of `X ×_R X` with both universal translations
onto it, all of whose solutions containing `X` are Néron models. -/
theorem exists_birationalGroupLaw_neron [Smooth X.hom] [IsSeparated X.hom]
    (hTE : TranslationExtensionProperty R K B X e) :
    ∃ m : BirationalGroupLaw X.hom,
      (∀ p : ↑(pullback X.hom X.hom),
        (pullback.fst X.hom X.hom ≫ X.hom).base p ≠ IsLocalRing.closedPoint R →
          p ∈ m.domain ∧
          p ∈ Set.range (leftTranslation X.hom m.domain m.mul m.mul_comp).base ∧
          p ∈ Set.range (rightTranslation X.hom m.domain m.mul m.mul_comp).base) ∧
      ∀ σ : m.Solution, σ.domain = ⊤ → NeronModelPropertyBundle R K σ.group.X.hom := by
  obtain ⟨m, h2, hgen⟩ := exists_birationalGroupLaw e hTE
  exact ⟨m, h2, fun σ hσ =>
    neronModelPropertyBundle σ hσ hTE (fun p hp => (h2 p hp).1) hgen⟩

/-- `Langlands.AbelianScheme.TranslationExtensionModelStatement` implies
`Langlands.AbelianScheme.NeronModelOfWeakNeronModelStatement`. -/
theorem neronModelOfWeakNeronModel_of_translationExtensionModel
    (h : TranslationExtensionModelStatement.{u}) : NeronModelOfWeakNeronModelStatement.{u} := by
  intro R K _ _ _ _ _ _ B W hWs hWsep hWlft hWqc hWiso hWN
  obtain ⟨X, e, hXs, hXsep, hXlft, hXqc, hXsurj, hTE⟩ :=
    h R K B W hWs hWsep hWlft hWqc hWiso hWN
  have := hXs
  have := hXsep
  obtain ⟨m, h2, h3⟩ := exists_birationalGroupLaw_neron hTE
  exact ⟨X, e, m, hXs, hXsep, hXlft, hXqc, hXsurj, h2, h3⟩

end Langlands.AbelianScheme.TranslationExtension
