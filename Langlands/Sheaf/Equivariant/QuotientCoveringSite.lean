import Langlands.Topology.LocalHomeomorphOpens
import Langlands.Sheaf.Equivariant.Induction
import Mathlib.Topology.Covering.Quotient

/-! # Descent along a quotient covering map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Sheaf.Equivariant.QuotientCovering

open TopCat.LocalHomeomorphOver

variable {X Y : TopCat.{0}} {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
  {p : X ⟶ Y} (hp : IsQuotientCoveringMap p G)

/-- The opens of the covering space, with their local-homeomorphism maps to the base. -/
def siteFunctor : ActionOpens G X ⥤ Y.LocalHomeomorphOver where
  obj U := MorphismProperty.Over.mk ⊤ (U.openSet.inclusion' ≫ p)
    (hp.isLocalHomeomorph.comp U.openSet.isOpenEmbedding.isLocalHomeomorph)
  map f := MorphismProperty.Over.homMk
    (TopCat.ofHom ⟨fun x => ⟨f.label • x.val, f.mapsTo x.val x.property⟩,
      ((continuous_const_smul f.label).comp continuous_subtype_val).subtype_mk _⟩)
    (by ext x; exact hp.map_smul f.label)
  map_id _ := by
    apply MorphismProperty.Over.Hom.ext
    ext x
    exact Subtype.ext (one_smul _ _)
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    ext x
    exact Subtype.ext (mul_smul _ _ _)

private theorem siteFunctor_map_apply {U V : ActionOpens G X} (f : U ⟶ V) (x : U.openSet) :
    ((siteFunctor hp).map f).left x = (⟨f.label • x.val, f.mapsTo x.val x.property⟩ : V.openSet) :=
  rfl

include hp in
/-- Two continuous lifts to a quotient covering are locally related by a deck element. -/
theorem exists_open_eq_smul {T : Type} [TopologicalSpace T] {f g : T → X}
    (hf : Continuous f) (hg : Continuous g) (h : p ∘ f = p ∘ g) (x : T) :
    ∃ (δ : G) (O : Set T), IsOpen O ∧ x ∈ O ∧ ∀ z ∈ O, g z = δ • f z := by
  obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.mp (congrFun h x).symm
  have he : p ∘ g = p ∘ (fun z => δ • f z) := by
    funext z
    exact (congrFun h z).symm.trans (hp.map_smul δ).symm
  exact ⟨δ, {z | g z = δ • f z},
    IsLocallyInjective.isOpen_eqLocus hg (hf.const_smul δ) hp.isLocalHomeomorph.isLocallyInjective he,
    hδ.symm, fun _ hz => hz⟩

/-- Every local homeomorphism over the base is covered by charts lifted to the cover. -/
instance siteFunctor_isCoverDense : (siteFunctor hp).IsCoverDense (topology Y) where
  is_cover T := by
    apply mem_topology_iff.mpr
    intro x
    obtain ⟨y, hy⟩ := hp.surjective (T.hom x)
    let hT : IsLocalHomeomorph T.hom := T.prop
    let e := hT.localInverseAt x
    let U : ActionOpens G X := ⟨⟨p ⁻¹' e.source, e.open_source.preimage p.hom.continuous⟩⟩
    let b : (siteFunctor hp).obj U ⟶ T := MorphismProperty.Over.homMk
      (TopCat.ofHom ⟨fun z : U.openSet => e (p z.val),
        e.continuousOn.comp_continuous (p.hom.continuous.comp continuous_subtype_val) fun z => z.2⟩)
      (by ext z; exact hT.apply_localInverseAt_of_mem (x := x) z.2)
    let z : U.openSet := ⟨y, by
      change p y ∈ e.source
      rw [hy]
      exact hT.apply_self_mem_localInverseAt_source⟩
    refine ⟨_, b, Presieve.in_coverByImage _ _, z, ?_⟩
    change e (p y) = x
    rw [hy, hT.localInverseAt_apply_self]

/-- A map of charts is locally one of the original labelled deck maps. -/
instance siteFunctor_isLocallyFull : (siteFunctor hp).IsLocallyFull (topology Y) where
  functorPushforward_imageSieve_mem {U V} f := by
    apply mem_topology_iff.mpr
    intro x
    let u : U.openSet → X := Subtype.val
    let v : U.openSet → X := fun z => (f.left z : V.openSet).val
    have he : p ∘ u = p ∘ v := by
      funext z
      exact (ConcreteCategory.congr_hom (MorphismProperty.Over.w f) z).symm
    obtain ⟨δ, O, hO, hxO, hδ⟩ := exists_open_eq_smul hp continuous_subtype_val
      (continuous_subtype_val.comp f.left.hom.continuous) he x
    let W : ActionOpens G X := ⟨⟨u '' O, U.openSet.isOpenEmbedding.isOpenMap _ hO⟩⟩
    let i : W ⟶ U := ActionOpens.inclusionHom (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    let j : W ⟶ V := ⟨δ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [← hδ z hz]
      exact (f.left z : V.openSet).property⟩
    have hj : (siteFunctor hp).map j = (siteFunctor hp).map i ≫ f := by
      apply MorphismProperty.Over.Hom.ext
      ext w
      apply Subtype.ext
      obtain ⟨z, hz, e⟩ := w.property
      have ez : ((siteFunctor hp).map i).left w = z :=
        Subtype.ext (by change (1 : G) • w.val = z.val; simpa using e.symm)
      change δ • w.val = (f.left (((siteFunctor hp).map i).left w) : V.openSet).val
      rw [ez, ← e]
      exact (hδ z hz).symm
    refine ⟨_, (siteFunctor hp).map i, Sieve.image_mem_functorPushforward _ _ ⟨j, hj⟩,
      ⟨x.val, x, hxO, rfl⟩, ?_⟩
    exact Subtype.ext (one_smul _ _)

/-- Freeness gives equality of labels whenever the common source contains a point. -/
instance siteFunctor_isLocallyFaithful : (siteFunctor hp).IsLocallyFaithful (topology Y) where
  functorPushforward_equalizer_mem {U V} f g h := by
    apply mem_topology_iff.mpr
    intro x
    have he := ConcreteCategory.congr_hom (congrArg (fun k => k.left) h) x
    have hfg : f = g := by
      apply ActionOpens.Hom.ext
      exact hp.isCancelSMul.right_cancel f.label g.label x.val (congrArg Subtype.val he)
    have hi : Sieve.equalizer f g (𝟙 U) := by simp [hfg]
    exact ⟨_, (siteFunctor hp).map (𝟙 U), Sieve.image_mem_functorPushforward _ _ hi,
      x, by simp⟩

/-- The topology of the transport site is the topology induced from the site over the base. -/
instance siteFunctor_isDenseSubsite : (siteFunctor hp).IsDenseSubsite (transportTopology G X)
    (topology Y) where
  functorPushforward_mem_iff {U S} := by
    rw [mem_topology_iff, mem_transportTopology_iff_exists_smul]
    constructor
    · intro h x hx
      obtain ⟨T, f, ⟨V, i, j, hi, rfl⟩, z, hz⟩ := h ⟨x, hx⟩
      exact ⟨V, i, hi, (j.left z : V.openSet).val, (j.left z : V.openSet).property,
        congrArg Subtype.val hz⟩
    · intro h x
      obtain ⟨V, i, hi, z, hz, hzx⟩ := h x.val x.property
      exact ⟨_, (siteFunctor hp).map i, Sieve.image_mem_functorPushforward _ _ hi,
        ⟨z, hz⟩, Subtype.ext hzx⟩

/-- Ordinary sheaves over the base are equivalent to equivariant sheaves on the cover. -/
def sheafEquiv (R : Type) [CommRing R] :
    TopCat.Sheaf (ModuleCat.{0} R) Y ≌ TopologicalSheaf G X (ModuleCat.{0} R) :=
  (opensSheafEquiv Y (ModuleCat.{0} R)).trans
    ((Functor.IsDenseSubsite.sheafEquiv (transportTopology G X) (topology Y)
      (siteFunctor hp) (ModuleCat.{0} R)).symm.trans
      (sheafEquivalence G X (ModuleCat.{0} R)).symm)

end Langlands.Sheaf.Equivariant.QuotientCovering
