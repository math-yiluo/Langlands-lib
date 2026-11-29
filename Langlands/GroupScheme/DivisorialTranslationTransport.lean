import Langlands.GroupScheme.DivisorialGroupTranslation
import Langlands.GroupScheme.RationalTranslationLaws
import Langlands.AlgebraicGeometry.DivisorialModelLift
import Langlands.AlgebraicGeometry.RationalMapOpenRepresentative

/-! # A height-one image under transported rational translation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry GroupTranslationChart

set_option backward.isDefEq.respectTransparency false

private theorem properSeparated {X S : Scheme.{u}} (p : X ⟶ S) [IsProper p]
    [S.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from p]; infer_instance⟩

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  (c : Compactification G.X.hom)

/-- The original group open is a chart on its compactification. -/
def compactificationChart : GroupTranslationChart G (Over.mk c.g) where
  U := G.X
  toGroup := 𝟙 G.X
  toModel := Over.homMk c.i c.comm.symm
  group_open := inferInstanceAs (IsOpenImmersion (𝟙 G.X.left))
  model_open := c.isOpenImmersion
  nonempty := ⟨(1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X).left (IsLocalRing.closedPoint k)⟩

section Model

variable [IsIntegral c.Z] {V : ValuationSubring c.Z.functionField}
  {a : Spec (CommRingCat.of V) ⟶ c.Z} (m : ProperDivisorialModel V a)

private instance : IsIntegral (Over.mk c.g).left := inferInstanceAs (IsIntegral c.Z)

private instance [m.Z.IsSeparated] : (Over.mk (m.modification ≫ c.g)).left.IsSeparated :=
  inferInstanceAs m.Z.IsSeparated

private abbrev chartOpen : G.X.left.Opens := c.i ⁻¹ᵁ m.commonOpen

private def chartToCommonOpen : (chartOpen G c m).toScheme ⟶ m.commonOpen :=
  IsOpenImmersion.lift m.commonOpen.ι ((chartOpen G c m).ι ≫ c.i) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.property)

private theorem chartToCommonOpen_comp :
    chartToCommonOpen G c m ≫ m.commonOpen.ι = (chartOpen G c m).ι ≫ c.i :=
  IsOpenImmersion.lift_fac _ _ _

private theorem chartOpen_nonempty [IsDominant c.i] : Nonempty (chartOpen G c m) := by
  obtain ⟨_, hz, x, rfl⟩ := c.i.denseRange.inter_open_nonempty _ m.commonOpen.isOpen
    m.dense_commonOpen.nonempty
  exact ⟨⟨x, hz⟩⟩

private def modelChart [IsDominant c.i] :
    GroupTranslationChart G (Over.mk (m.modification ≫ c.g)) where
  U := Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOver G.X (chartOpen G c m)
  toGroup := Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.openOverι G.X (chartOpen G c m)
  toModel := Over.homMk (chartToCommonOpen G c m ≫ m.openEmbedding) (by
    change (chartToCommonOpen G c m ≫ m.openEmbedding) ≫ (m.modification ≫ c.g) =
      (chartOpen G c m).ι ≫ G.X.hom
    rw [Category.assoc, ← Category.assoc m.openEmbedding, m.openEmbedding_comp,
      ← Category.assoc, chartToCommonOpen_comp, Category.assoc, ← c.comm])
  group_open := inferInstance
  model_open := by
    have : IsOpenImmersion c.i := c.isOpenImmersion
    have : IsOpenImmersion (chartToCommonOpen G c m ≫ m.commonOpen.ι) := by
      rw [chartToCommonOpen_comp]
      infer_instance
    have : IsOpenImmersion (chartToCommonOpen G c m) :=
      IsOpenImmersion.of_comp _ m.commonOpen.ι
    have : IsOpenImmersion m.openEmbedding := m.isOpenImmersion_openEmbedding
    exact inferInstanceAs (IsOpenImmersion (chartToCommonOpen G c m ≫ m.openEmbedding))
  nonempty := chartOpen_nonempty G c m

private theorem modelChart_comp [IsDominant c.i] :
    (modelChart G c m).toModel.left ≫ m.modification =
      (modelChart G c m).toGroup.left ≫ c.i := by
  change (chartToCommonOpen G c m ≫ m.openEmbedding) ≫ m.modification = _
  rw [Category.assoc, m.openEmbedding_comp, chartToCommonOpen_comp]
  rfl

/-- The model's common chart is the full inverse image of the old open. -/
private theorem model_range :
    Set.range m.openEmbedding = m.modification ⁻¹' (m.commonOpen : Set c.Z) := by
  have : IsProper m.modification := m.isProper_modification
  have : IsOpenImmersion m.openEmbedding := m.isOpenImmersion_openEmbedding
  have : IsDominant m.openEmbedding := m.isDominant_openEmbedding
  let U := m.modification ⁻¹ᵁ m.commonOpen
  have hmem (x : m.commonOpen) : m.openEmbedding x ∈ U := by
    change (m.openEmbedding ≫ m.modification) x ∈ m.commonOpen
    rw [m.openEmbedding_comp]
    exact x.property
  let j := IsOpenImmersion.lift U.ι m.openEmbedding (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hmem x)
  have hj : j ≫ U.ι = m.openEmbedding := IsOpenImmersion.lift_fac _ _ _
  let r := m.modification ∣_ m.commonOpen
  have hsec : j ≫ r = 𝟙 _ := by
    apply (cancel_mono m.commonOpen.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hj, m.openEmbedding_comp,
      Category.id_comp]
  have : IsSeparated r := inferInstanceAs (IsSeparated (m.modification ∣_ m.commonOpen))
  have : IsClosedImmersion (j ≫ r) := by rw [hsec]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j r
  have : IsDominant (j ≫ U.ι) := hj.symm ▸ inferInstance
  have : IsDominant j := IsDominant.of_comp_of_isOpenImmersion j U.ι
  have : Surjective j :=
    surjective_of_isDominant_of_isClosed_range j j.isClosedEmbedding.isClosed_range
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact hmem x
  · intro hz
    obtain ⟨x, hx⟩ := j.surjective ⟨z, hz⟩
    refine ⟨x, ?_⟩
    change _ = U.ι ⟨z, hz⟩
    rw [← hx]
    exact (congrArg (fun f : m.commonOpen.toScheme ⟶ m.Z ↦ f x) hj).symm

set_option maxHeartbeats 1600000 in
private theorem rationalLift_eq {P : Scheme.{u}} [IsIntegral P] [c.Z.IsSeparated]
    [m.Z.IsSeparated] (f g : P.PartialMap m.Z) [IsDominant (g.hom ≫ m.modification)]
    (h : (f.compHom m.modification).toRationalMap = (g.compHom m.modification).toRationalMap) :
    f.toRationalMap = g.toRationalMap := by
  let I := f.domain ⊓ g.domain
  let fl := P.homOfLE (inf_le_left : I ≤ f.domain) ≫ f.hom
  let gr := P.homOfLE (inf_le_right : I ≤ g.domain) ≫ g.hom
  have e := (Scheme.PartialMap.equiv_iff_of_isSeparated (S := ⊤_ Scheme)
    (f := f.compHom m.modification) (g := g.compHom m.modification)).mp
      (Scheme.PartialMap.toRationalMap_eq_iff.mp h)
  change _ ≫ f.hom ≫ m.modification = _ ≫ g.hom ≫ m.modification at e
  rw [← Category.assoc, ← Category.assoc] at e
  change fl ≫ m.modification = gr ≫ m.modification at e
  have hd : Dense (I : Set P) :=
    f.dense_domain.inter_of_isOpen_left g.dense_domain f.domain.isOpen
  have : IsDominant (P.homOfLE (inf_le_right : I ≤ g.domain)) :=
    Opens.isDominant_homOfLE hd _
  have : IsDominant (gr ≫ m.modification) := by
    change IsDominant ((_ ≫ g.hom) ≫ m.modification)
    rw [Category.assoc]
    infer_instance
  let U := (gr ≫ m.modification) ⁻¹ᵁ m.commonOpen
  have : Nonempty I.toScheme := hd.nonempty.to_subtype
  have : IsIntegral I.toScheme := isIntegral_of_isOpenImmersion I.ι
  have hU : (U : Set I.toScheme).Nonempty := by
    obtain ⟨_, hz, x, rfl⟩ := (gr ≫ m.modification).denseRange.inter_open_nonempty _
      m.commonOpen.isOpen m.dense_commonOpen.nonempty
    exact ⟨x, hz⟩
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hU)
  have : IsOpenImmersion m.openEmbedding := m.isOpenImmersion_openEmbedding
  have hf : Set.range (U.ι ≫ fl) ⊆ Set.range m.openEmbedding := by
    rintro _ ⟨z, rfl⟩
    rw [model_range (G := G) c m]
    change (fl ≫ m.modification) (U.ι z) ∈ m.commonOpen
    rw [e]
    exact z.property
  have hg : Set.range (U.ι ≫ gr) ⊆ Set.range m.openEmbedding := by
    rintro _ ⟨z, rfl⟩
    rw [model_range (G := G) c m]
    exact z.property
  let α := IsOpenImmersion.lift m.openEmbedding (U.ι ≫ fl) hf
  let β := IsOpenImmersion.lift m.openEmbedding (U.ι ≫ gr) hg
  have hα : α ≫ m.openEmbedding = U.ι ≫ fl := IsOpenImmersion.lift_fac _ _ _
  have hβ : β ≫ m.openEmbedding = U.ι ≫ gr := IsOpenImmersion.lift_fac _ _ _
  have hab : α = β := by
    apply (cancel_mono m.commonOpen.ι).mp
    rw [← m.openEmbedding_comp, ← Category.assoc, ← Category.assoc, hα, hβ]
    simpa only [Category.assoc] using congrArg (U.ι ≫ ·) e
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  apply (Scheme.PartialMap.equiv_iff_of_isSeparated (S := ⊤_ Scheme)).mpr
  change fl = gr
  apply AlgebraicGeometry.ext_of_isDominant U.ι
  rw [← hα, ← hβ, hab]

set_option maxHeartbeats 2500000 in
private theorem transportedTranslation_comp [Smooth G.X.hom] [ConnectedSpace G.X.left]
    [IsDominant c.i] [IsIntegral (pullback G.X.hom c.g)] [m.Z.IsSeparated] :
    (((compactificationChart G c).maximalTranslation (modelChart G c m)).compHom
      m.modification).toRationalMap = (compactificationTranslation G c).toRationalMap := by
  have : IsOpenImmersion c.i := c.isOpenImmersion
  have : IsProper c.g := c.isProper
  have : c.Z.IsSeparated := properSeparated c.g
  let A := compactificationChart G c
  let B := modelChart G c m
  let B₀ := Over.mk c.g
  let P := G.X ⊗ B₀
  let r := compactificationTranslation G c
  let T := Over.mk (r.domain.ι ≫ P.hom)
  have : Nonempty T.left := r.dense_domain.nonempty.to_subtype
  have : IsIntegral T.left := isIntegral_of_isOpenImmersion r.domain.ι
  let j : T ⟶ P := Over.homMk r.domain.ι rfl
  let x₀ : T.left ⟶ G.X.left := IsOpenImmersion.lift c.i
    (r.domain.ι ≫ pullback.snd G.X.hom c.g) (by
      rintro _ ⟨z, rfl⟩
      exact z.property)
  have hx₀ : x₀ ≫ c.i = r.domain.ι ≫ pullback.snd G.X.hom c.g :=
    IsOpenImmersion.lift_fac _ _ _
  let x : T ⟶ G.X := Over.homMk x₀ (by
    change x₀ ≫ G.X.hom = r.domain.ι ≫ P.hom
    calc
      _ = x₀ ≫ c.i ≫ c.g := congrArg (x₀ ≫ ·) c.comm
      _ = r.domain.ι ≫ pullback.snd G.X.hom c.g ≫ c.g := by
        rw [← Category.assoc, hx₀, Category.assoc]
      _ = _ := congrArg (r.domain.ι ≫ ·) pullback.condition.symm)
  let g : T ⟶ G.X := j ≫ fst G.X B₀
  let f := g * x
  have hf : f.left ≫ c.i = r.hom := rfl
  have : IsDominant (f.left ≫ c.i) := by
    rw [hf]
    exact compactificationTranslation_dominant G c
  have : IsDominant f.left := IsDominant.of_comp_of_isOpenImmersion f.left c.i
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  have : IsIntegral G.X.left := isIntegral_of_smooth_geometricallyConnected G.X.hom
  let t := fromGenericTest T
  obtain ⟨b, hb⟩ := exists_genericLift B.toGroup f
  have hb' : (t ≫ g) * ((t ≫ x) ≫ A.toGroup) = b ≫ B.toGroup := by
    rw [hb]
    change _ * ((t ≫ x) ≫ 𝟙 G.X) = t ≫ (g * x)
    rw [Category.comp_id, MonObj.comp_mul]
  obtain ⟨w, hw, hwa⟩ := exists_lift_chart_product A B (t ≫ g) (t ≫ x) b hb'
  have hw' : w ≫ A.domainInclusion B = t ≫ j := by
    rw [hw]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, Category.assoc]
      apply Over.OverMorphism.ext
      change t.left ≫ x₀ ≫ c.i = t.left ≫ r.domain.ι ≫ pullback.snd G.X.hom c.g
      rw [hx₀]
  have hwa' : w.left ≫ (A.maximalTranslation B).hom ≫ m.modification = t.left ≫ r.hom := by
    have he := congrArg Over.Hom.left hwa
    change w.left ≫ (A.maximalTranslation B).hom = b.left ≫ B.toModel.left at he
    rw [← Category.assoc, he, Category.assoc, modelChart_comp G c m]
    have hbf := congrArg Over.Hom.left hb
    change b.left ≫ B.toGroup.left = t.left ≫ f.left at hbf
    rw [← Category.assoc, hbf, Category.assoc, hf]
  have : IsDominant r.domain.ι := Opens.isDominant_ι r.dense_domain
  have he : t.left ≫ r.domain.ι = w.left ≫ (A.maximalTranslation B).domain.ι :=
    (congrArg Over.Hom.left hw').symm
  exact (rationalMap_eq_of_common_dominant_test r
    ((A.maximalTranslation B).compHom m.modification) t.left w.left he hwa'.symm).symm

end Model

/-- The transported translation maps a divisorial point over the old
boundary to a height-one point of the proper normal target. -/
structure DivisorialTranslationData [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left]
    (A : GroupTranslationChart G Y) where
  target : Over (Spec (CommRingCat.of k))
  [proper : IsProper target.hom]
  [integral : IsIntegral target.left]
  [separated : target.left.IsSeparated]
  normal : ∀ z : target.left, IsIntegrallyClosed (target.left.presheaf.stalk z)
  chart : GroupTranslationChart G target
  point : (A.domainOver chart).left
  source_dvr :
    let : IsIntegral (G.X ⊗ Y).left := modelProduct_integral G Y
    IsDiscreteValuationRing ((G.X ⊗ Y).left.presheaf.stalk ((A.domainInclusion chart).left point))
  source_over_nongeneric : (snd G.X Y).left ((A.domainInclusion chart).left point) ≠
    genericPoint Y.left
  image_height_one : ringKrullDim (target.left.presheaf.stalk ((A.actionHom chart).left point)) = 1

attribute [instance] DivisorialTranslationData.proper DivisorialTranslationData.integral
  DivisorialTranslationData.separated

/-- A nonproper smooth connected group has a divisorial boundary translation
with height-one image on a proper normal model. -/
def DivisorialTranslationTransportStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (d : SmoothFieldCartierBoundaryCompactification G.X.hom), ¬ IsProper G.X.hom →
    let : IsIntegral (Over.mk d.val.g).left := d.property.1
    Nonempty (DivisorialTranslationData G (compactificationChart G d.val))

set_option maxHeartbeats 3500000 in
/-- Restrict the boundary valuation, expose its centre on the proper
modification, and compare the transported translation with the local lift. -/
theorem exists_divisorialTranslationData : DivisorialTranslationTransportStatement (k := k) := by
  intro G _ _ d hp
  let c := d.val
  let Y := Over.mk c.g
  let P := G.X ⊗ Y
  let π := (snd G.X Y).left
  have : IsIntegral c.Z := d.property.1
  have : IsIntegral Y.left := d.property.1
  have : IsIntegral (pullback G.X.hom c.g) := compactificationTranslationSource_integral G c
  have : IsIntegral (G.X ⊗ Over.mk c.g).left := inferInstanceAs
    (IsIntegral (pullback G.X.hom c.g))
  have : IsDominant c.i := d.property.2.1
  have : IsOpenImmersion c.i := c.isOpenImmersion
  have : IsProper c.g := c.isProper
  have : c.Z.IsSeparated := properSeparated c.g
  let t := maximalCompactificationTranslation G c
  have htne : Nonempty t.domain.toScheme := t.dense_domain.nonempty.to_subtype
  have : IsIntegral t.domain.toScheme := isIntegral_of_isOpenImmersion t.domain.ι
  have : IsDominant t.hom := maximalCompactificationTranslation_dominant G c
  have : LocallyOfFiniteType (t.hom ≫ c.g) := by
    change LocallyOfFiniteType ((maximalCompactificationTranslation G c).hom ≫ c.g)
    rw [maximalCompactificationTranslation_over]
    infer_instance
  obtain ⟨x, hdvr, hxBound, hxTr⟩ := exists_divisorialBoundaryTranslation G d hp
  have : IsDiscreteValuationRing (t.domain.toScheme.presheaf.stalk x) := hdvr
  have : ValuationRing (t.domain.toScheme.presheaf.stalk x) := inferInstance
  have hη : genericPoint c.Z ∈ c.i.opensRange :=
    (genericPoint_spec c.Z).mem_open_set_iff c.i.opensRange.isOpen |>.mpr
      (by
        rw [Set.univ_inter]
        let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := 1
        exact ⟨_, e.left (IsLocalRing.closedPoint k), rfl⟩)
  have hfx : t.hom x ≠ genericPoint c.Z := fun e ↦ hxBound (e ▸ hη)
  have hπx : π (t.domain.ι x) ≠ genericPoint c.Z := by
    intro e
    exact hxBound ((compactificationTranslation_preserves_boundary G c x).mpr (e ▸ hη))
  let V := restrictedStalkValuation t.hom x
  let a := restrictedValuationCenter t.hom x
  have h₀ : a (IsLocalRing.closedPoint V) ≠ genericPoint c.Z := by
    rw [show a (IsLocalRing.closedPoint V) = t.hom x from
      restrictedValuationCenter_closedPoint t.hom x]
    exact hfx
  have htr := restrictedValuationResidueTrdeg_le_one_drop t.hom x (t.hom ≫ c.g) c.g rfl hxTr
  let m := properDivisorialModel c.g d.property.2.2.1 V (restrictedValuationBase t.hom x c.g)
    a (restrictedValuationCenter_over t.hom x c.g) (restrictedValuationCenter_generic t.hom x) h₀ htr
  let Z := Over.mk (m.modification ≫ c.g)
  have : IsProper m.modification := m.isProper_modification
  have : IsProper Z.hom := inferInstanceAs (IsProper (m.modification ≫ c.g))
  have : IsIntegral Z.left := m.isIntegral
  have : m.Z.IsSeparated := properSeparated (m.modification ≫ c.g)
  have : Z.left.IsSeparated := ‹m.Z.IsSeparated›
  let A := compactificationChart G c
  let B := modelChart G c m
  obtain ⟨b, hxb, hb, hdim⟩ := exists_partialMap_to_divisorialModel t.hom x m
  let j := b.domain.ι ≫ t.domain.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (b.domain.ι ≫ t.domain.ι))
  have : IsDominant t.domain.ι := Opens.isDominant_ι t.dense_domain
  have : IsDominant b.domain.ι := Opens.isDominant_ι b.dense_domain
  have : IsDominant j := inferInstanceAs (IsDominant (b.domain.ι ≫ t.domain.ι))
  let l := partialMapOfOpenImmersion j b.hom
  have hlj : j.isoOpensRange.hom ≫ l.domain.ι = j :=
    Scheme.Hom.isoOpensRange_hom_ι j
  have hlf := partialMapOfOpenImmersion_fac j b.hom
  have hlcomp : j.isoOpensRange.hom ≫ (l.compHom m.modification).hom = b.domain.ι ≫ t.hom := by
    change j.isoOpensRange.hom ≫ l.hom ≫ m.modification = _
    rw [← Category.assoc, hlf, hb]
  have : IsDominant (j.isoOpensRange.hom ≫ (l.compHom m.modification).domain.ι) :=
    hlj.symm ▸ inferInstance
  have hlR : (l.compHom m.modification).toRationalMap = t.toRationalMap :=
    rationalMap_eq_of_common_dominant_test _ _ j.isoOpensRange.hom b.domain.ι hlj hlcomp
  have : IsDominant (j.isoOpensRange.hom ≫ (l.hom ≫ m.modification)) := by
    rw [← Category.assoc, hlf, hb]
    infer_instance
  have : IsDominant (l.hom ≫ m.modification) := IsDominant.of_comp j.isoOpensRange.hom _
  have htR : t.toRationalMap = (compactificationTranslation G c).toRationalMap :=
    (compactificationTranslation G c).toRationalMap.toRationalMap_toPartialMap
  have hR := rationalLift_eq (G := G) c m (A.maximalTranslation B) l
    ((transportedTranslation_comp G c m).trans (hlR.trans htR).symm)
  have hl : l.toRationalMap = (A.translation B).toRationalMap :=
    hR.symm.trans (A.translation B).toRationalMap.toRationalMap_toPartialMap
  obtain ⟨v, hv, hva⟩ := exists_lift_maximal_domain_of_open (A.translation B).toRationalMap j b.hom hl
  let x' : b.domain := ⟨x, hxb⟩
  have hvx : (A.domainInclusion B).left (v x') = t.domain.ι x :=
    congrArg (fun f : b.domain.toScheme ⟶ P.left ↦ f x') hv
  have hvz : (A.actionHom B).left (v x') = b.hom x' :=
    congrArg (fun f : b.domain.toScheme ⟶ Z.left ↦ f x') hva
  have hFull : IsDiscreteValuationRing (P.left.presheaf.stalk (t.domain.ι x)) := by
    change IsDiscreteValuationRing ((pullback G.X.hom c.g).presheaf.stalk (t.domain.ι x))
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (asIso (t.domain.ι.stalkMap x)).commRingCatIsoToRingEquiv.symm
  refine ⟨{
    target := Z
    normal := m.normal
    chart := B
    point := v x'
    source_dvr := ?_
    source_over_nongeneric := ?_
    image_height_one := ?_ }⟩
  · rw [hvx]
    exact hFull
  · rw [hvx]
    exact hπx
  · rw [hvz]
    exact hdim

end Langlands.GroupScheme
