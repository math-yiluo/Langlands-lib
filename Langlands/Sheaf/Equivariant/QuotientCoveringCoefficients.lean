import Langlands.Sheaf.Equivariant.QuotientCoveringSite
import Langlands.Sheaf.Equivariant.LocallyConstantDescent
import Langlands.Sheaf.Equivariant.NaturalActionSheaf
import Langlands.Cohomology.GaloisCovering

/-! # Sections and coefficients under covering descent -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Cohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Sheaf.Equivariant.QuotientCovering

open TopCat.LocalHomeomorphOver

variable {X Y : TopCat.{0}} {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
  {p : X ⟶ Y} (hp : IsQuotientCoveringMap p G)

variable (G) in
/-- The opens of the base give invariant opens of the cover. -/
def preimageOpens (p : X ⟶ Y) : Opens Y ⥤ ActionOpens G X :=
  Opens.map p ⋙ ActionOpens.inclusion G X

/-- Each deck transformation carries the preimage of a base open into itself. -/
def deckAt (V : Opens Y) (δ : G) :
    (preimageOpens G p).obj V ⟶ (preimageOpens G p).obj V :=
  ⟨δ, fun x hx => by
    change p (δ • x) ∈ V
    rw [hp.map_smul]
    exact hx⟩

/-- The contravariant action on sections over every preimage open. -/
def preimageAction : NaturalAction G (preimageOpens G p) where
  act V :=
    { toFun δ := MulOpposite.op (End.of (deckAt hp V δ⁻¹))
      map_one' := by
        apply MulOpposite.unop_injective
        apply End.ext
        apply ActionOpens.Hom.ext
        exact inv_one
      map_mul' δ ε := by
        apply MulOpposite.unop_injective
        apply End.ext
        apply ActionOpens.Hom.ext
        exact mul_inv_rev δ ε }
  comm f δ := ActionOpens.Hom.ext (by change 1 * δ⁻¹ = δ⁻¹ * 1; simp)

/-- The covering over an open, as an arrow of the local-homeomorphism site. -/
def toBaseOpen (V : Opens Y) :
    (siteFunctor hp).obj ((preimageOpens G p).obj V) ⟶ (opensInclusion Y).obj V :=
  MorphismProperty.Over.homMk
    (TopCat.ofHom ⟨fun x => ⟨p x.val, x.property⟩,
      (p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by ext x; rfl)

/-- The inverse image of each open is a Galois covering in the site. -/
def galoisOverOpen (V : Opens Y) : GaloisCovering (topology Y) G
    ((siteFunctor hp).obj ((preimageOpens G p).obj V)) ((opensInclusion Y).obj V) where
  p := toBaseOpen hp V
  covering := by
    apply mem_topology_iff.mpr
    intro y
    obtain ⟨x, hx⟩ := hp.surjective (y : V).val
    exact ⟨_, toBaseOpen hp V, Sieve.ofArrows_mk _ _ (), ⟨x, by
      change p x ∈ V
      rw [hx]
      exact (y : V).property⟩, Subtype.ext hx⟩
  deck δ := (siteFunctor hp).map (deckAt hp V δ)
  deck_one := by rw [← (siteFunctor hp).map_id]; rfl
  deck_mul δ ε := by rw [← (siteFunctor hp).map_comp]; rfl
  deck_comp δ := by
    apply MorphismProperty.Over.Hom.ext
    ext x
    exact Subtype.ext (hp.map_smul δ)
  locally_transitive {T} f g he := by
    apply mem_topology_iff.mpr
    intro x
    let a : _ → X := fun z => (f.left z).val
    let b : _ → X := fun z => (g.left z).val
    have h : p ∘ a = p ∘ b := by
      funext z
      exact congrArg Subtype.val (ConcreteCategory.congr_hom (congrArg (fun k => k.left) he) z)
    obtain ⟨δ, O, hO, hxO, hδ⟩ := exists_open_eq_smul hp
      (continuous_subtype_val.comp f.left.hom.continuous)
      (continuous_subtype_val.comp g.left.hom.continuous) h x
    let j : TopCat.of ↥O ⟶ T.left :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let W : Y.LocalHomeomorphOver := MorphismProperty.Over.mk ⊤
      (j ≫ T.hom) (T.prop.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    let i : W ⟶ T := MorphismProperty.Over.homMk j rfl
    refine ⟨W, i, ⟨δ, ?_⟩, ⟨x, hxO⟩, rfl⟩
    apply MorphismProperty.Over.Hom.ext
    ext z
    exact Subtype.ext (hδ z.val z.property)
  locally_free {T} f δ he := by
    classical
    by_cases h : Nonempty T.left
    · obtain ⟨x⟩ := h
      left
      have hx := congrArg Subtype.val
        (ConcreteCategory.congr_hom (congrArg (fun k => k.left) he) x)
      exact hp.isCancelSMul.right_cancel δ 1 _ (hx.trans (one_smul _ _).symm)
    · right
      exact mem_topology_iff.mpr fun x => (h ⟨x⟩).elim

variable (R : Type) [CommRing R]

local notation "Mod" => ModuleCat.{0} R
local notation "SiteSheaf" => Sheaf (topology Y) Mod

private def restrictionToInvariant (B : SiteSheaf) (V : Opens Y) :
    B.obj.obj (op ((opensInclusion Y).obj V)) →ₗ[R]
      ((preimageAction hp).invariantPresheaf R ((siteFunctor hp).op ⋙ B.obj)).obj (op V) :=
  LinearMap.codRestrict _ (B.obj.map (toBaseOpen hp V).op).hom fun s δ => by
    change B.obj.map (((siteFunctor hp).map (deckAt hp V δ⁻¹)).op)
      (B.obj.map (toBaseOpen hp V).op s) = B.obj.map (toBaseOpen hp V).op s
    have hd : (siteFunctor hp).map (deckAt hp V δ⁻¹) ≫ toBaseOpen hp V = toBaseOpen hp V :=
      (galoisOverOpen hp V).deck_comp δ⁻¹
    rw [GaloisCovering.map_map_apply, hd]

private theorem restrictionToInvariant_bijective (B : SiteSheaf) (V : Opens Y) :
    Function.Bijective (restrictionToInvariant hp R B V) := by
  constructor
  · intro s t h
    exact (galoisOverOpen hp V).map_p_injective B (congrArg Subtype.val h)
  · intro s
    obtain ⟨t, ht⟩ := (galoisOverOpen hp V).exists_map_p_eq B s.val fun δ => by
      have h := s.property δ⁻¹
      change B.obj.map ((siteFunctor hp).map (deckAt hp V δ⁻¹⁻¹)).op s.val = s.val at h
      rw [inv_inv] at h
      exact h
    exact ⟨t, Subtype.ext ht⟩

private def restrictionToInvariantIso (B : SiteSheaf) (V : Opens Y) :
    (((opensSheafEquiv Y Mod).inverse ⋙
      sheafToPresheaf (Opens.grothendieckTopology Y) Mod).obj B).obj (op V) ≅
      ((sheafToPresheaf (topology Y) Mod ⋙
        (Functor.whiskeringLeft _ _ Mod).obj (siteFunctor hp).op ⋙
        (preimageAction hp).invariantFunctor R).obj B).obj (op V) :=
  (LinearEquiv.ofBijective (restrictionToInvariant hp R B V)
    (restrictionToInvariant_bijective hp R B V)).toModuleIso

/-- Sections on a base open identify naturally with invariant sections on its preimage. -/
def baseSectionsInvariantIso :
    (opensSheafEquiv Y Mod).inverse ⋙ sheafToPresheaf (Opens.grothendieckTopology Y) Mod ≅
      sheafToPresheaf (topology Y) Mod ⋙
        (Functor.whiskeringLeft _ _ Mod).obj (siteFunctor hp).op ⋙
        (preimageAction hp).invariantFunctor R := by
  refine NatIso.ofComponents (fun B => ?_) ?_
  · refine NatIso.ofComponents (fun V => restrictionToInvariantIso hp R B V.unop) ?_
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change B.obj.map (toBaseOpen hp W.unop).op (B.obj.map ((opensInclusion Y).map f.unop).op s) =
      B.obj.map ((siteFunctor hp).map ((preimageOpens G p).map f.unop)).op
        (B.obj.map (toBaseOpen hp V.unop).op s)
    have h : toBaseOpen hp W.unop ≫ (opensInclusion Y).map f.unop =
        (siteFunctor hp).map ((preimageOpens G p).map f.unop) ≫ toBaseOpen hp V.unop := by
      apply MorphismProperty.Over.Hom.ext
      ext z
      apply Subtype.ext
      change p z.val = p ((1 : G) • z.val)
      rw [one_smul]
    rw [GaloisCovering.map_map_apply, GaloisCovering.map_map_apply, h]
  · intro B B' f
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (f.hom.naturality (toBaseOpen hp V.unop).op) s).symm

/-- Under the covering equivalence, the underlying base presheaf is given by invariant
sections on inverse images. -/
def descentPresheafIso :
    (sheafEquiv hp R).inverse ⋙ sheafToPresheaf (Opens.grothendieckTopology Y) Mod ≅
      toTransportPresheaf G X Mod ⋙ (preimageAction hp).invariantFunctor R := by
  let e := Functor.IsDenseSubsite.sheafEquiv (transportTopology G X) (topology Y) (siteFunctor hp) Mod
  let d := sheafEquivalence G X Mod
  exact Functor.isoWhiskerLeft (d.functor ⋙ e.functor) (baseSectionsInvariantIso hp R) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft d.functor e.unitIso.symm)
      (sheafToPresheaf (transportTopology G X) Mod ⋙ (preimageAction hp).invariantFunctor R)

end Langlands.Sheaf.Equivariant.QuotientCovering
