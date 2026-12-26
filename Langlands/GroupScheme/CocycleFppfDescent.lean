import Langlands.GroupScheme.FppfAffineModel
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent
import Langlands.AbelianScheme.KernelBaseChange

/-! # Torsors from cocycles on fppf covers of an arbitrary base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.AlgebraicSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.CocycleFppfDescent

variable {S : Scheme.{u}} {G : GroupScheme S} {U : Over S} (ξ : Cocycle G U)

/-- A point over `T` of the torsor glued from `ξ`, recorded by the group point carrying the
image of each point of `U` to it. -/
@[ext] structure Family (T : Over S) where
  /-- The group point carrying the image of `a` to the point `t`. -/
  val : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ U) → (W ⟶ G.X)
  naturality : ∀ {W V : Over S} (i : V ⟶ W) (t : W ⟶ T) (a : W ⟶ U),
    i ≫ val t a = val (i ≫ t) (i ≫ a)
  cocycle : ∀ {W : Over S} (t : W ⟶ T) (a b : W ⟶ U), val t a = val t b * ξ.toFun b a

variable {ξ} {T V W : Over S}

/-- Reindex the parameter of a family. -/
def Family.restrict (x : Family ξ T) (i : V ⟶ T) : Family ξ V where
  val t a := x.val (t ≫ i) a
  naturality j t a := by rw [x.naturality, Category.assoc]
  cocycle t a b := x.cocycle _ a b

variable (ξ) in
/-- The presheaf of families on the full slice over `S`. -/
def sections : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := Family ξ T.unop
  map f := ↾fun x => x.restrict f.unop
  map_id T := by
    ext x : 3
    apply Family.ext
    funext W t a
    exact congrArg (fun k => x.val k a) (Category.comp_id t)
  map_comp f g := by
    ext x : 3
    apply Family.ext
    funext W t a
    exact congrArg (fun k => x.val k a) (Category.assoc t g.unop f.unop).symm

section Gluing

variable {C : Sieve T} (hC : C ∈ fppfTopology S T)
  (x : Presieve.FamilyOfElements (sections ξ) C.arrows) (hx : x.Compatible)

private theorem family_congr {f g : V ⟶ T} (hf : C f) (hg : C g) (e : f = g) :
    x f hf = x g hg := by subst g; rfl

include hx in
private theorem family_comp (t : W ⟶ T) (ht : C t) (i : V ⟶ W) (a : V ⟶ U) :
    (show Family ξ V from x (i ≫ t) (C.downward_closed ht i)).val (𝟙 V) a =
      (show Family ξ W from x t ht).val i a := by
  rw [hx.to_sieveCompatible t i ht]
  change (show Family ξ W from x t ht).val (𝟙 V ≫ i) a = _
  rw [Category.id_comp]

include hC hx in
private theorem glue_value (t : W ⟶ T) (a : W ⟶ U) :
    ∃! r : W ⟶ G.X, ∀ {V : Over S} (i : V ⟶ W) (hi : C (i ≫ t)),
      i ≫ r = (show Family ξ V from x (i ≫ t) hi).val (𝟙 V) (i ≫ a) := by
  let c : Presieve.FamilyOfElements (yoneda.obj G.X) (C.pullback t).arrows :=
    fun V i hi => (show Family ξ V from x (i ≫ t) hi).val (𝟙 V) (i ≫ a)
  have hc : c.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V U' i j hi
    let y : Family ξ V := x (i ≫ t) hi
    have hj := (C.pullback t).downward_closed hi j
    change (show Family ξ U' from x ((j ≫ i) ≫ t) hj).val (𝟙 U') ((j ≫ i) ≫ a) =
      j ≫ y.val (𝟙 V) (i ≫ a)
    rw [y.naturality, Category.comp_id, Category.assoc j i a]
    rw [family_congr x hj (C.downward_closed (show C (i ≫ t) from hi) j)
      (Category.assoc j i t)]
    exact family_comp x hx _ hi j _
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj G.X)
    _ ((fppfTopology S).pullback_stable t hC) c hc

include hC hx in
private theorem glue_family : ∃! y, x.IsAmalgamation y := by
  let b {W : Over S} (t : W ⟶ T) (a : W ⟶ U) : W ⟶ G.X :=
    (glue_value hC x hx t a).exists.choose
  have hb {W : Over S} (t : W ⟶ T) (a : W ⟶ U) {V : Over S} (i : V ⟶ W)
      (hi : C (i ≫ t)) : i ≫ b t a =
        (show Family ξ V from x (i ≫ t) hi).val (𝟙 V) (i ≫ a) :=
    (glue_value hC x hx t a).exists.choose_spec i hi
  have nat {W V : Over S} (j : V ⟶ W) (t : W ⟶ T) (a : W ⟶ U) :
      j ≫ b t a = b (j ≫ t) (j ≫ a) := by
    apply (glue_value hC x hx (j ≫ t) (j ≫ a)).unique _
      (glue_value hC x hx (j ≫ t) (j ≫ a)).exists.choose_spec
    intro U' i hi
    have hi' : C ((i ≫ j) ≫ t) := by rw [Category.assoc]; exact hi
    rw [← Category.assoc, hb t a _ hi', Category.assoc i j a,
      family_congr x hi' hi (Category.assoc i j t)]
  have coc {W : Over S} (t : W ⟶ T) (a a' : W ⟶ U) :
      b t a = b t a' * ξ.toFun a' a := by
    apply (glue_value hC x hx t a).unique
      (glue_value hC x hx t a).exists.choose_spec
    intro V i hi
    rw [MonObj.comp_mul, hb t a' i hi, ← ξ.naturality]
    exact ((show Family ξ V from x (i ≫ t) hi).cocycle _ _ _).symm
  refine ⟨(⟨b, nat, coc⟩ : Family ξ T), ?_, ?_⟩
  · intro W t ht
    apply Family.ext
    funext V i a
    change b (i ≫ t) a = _
    have h := hb (i ≫ t) a (𝟙 V) (by rw [Category.id_comp]; exact C.downward_closed ht i)
    rw [Category.id_comp, Category.id_comp (f := a),
      family_congr x _ (C.downward_closed ht i) (Category.id_comp _)] at h
    exact h.trans (family_comp x hx t ht i a)
  · intro y hy
    apply Family.ext
    funext W t a
    apply (glue_value hC x hx t a).unique _ (glue_value hC x hx t a).exists.choose_spec
    intro V i hi
    rw [← hy _ hi]
    change i ≫ (show Family ξ T from y).val t a =
      (show Family ξ T from y).val (𝟙 _ ≫ i ≫ t) (i ≫ a)
    rw [Category.id_comp, Family.naturality]

end Gluing

variable (ξ) in
/-- The families form an fppf sheaf. -/
theorem isSheaf : Presheaf.IsSheaf (fppfTopology S) (sections ξ) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T C hC x hx
  exact glue_family hC x hx

/-- The family of a point of the cover: the cocycle with that point as first argument. -/
def point (c : T ⟶ U) : Family ξ T where
  val t a := ξ.toFun (t ≫ c) a
  naturality i t a := by rw [← ξ.naturality, Category.assoc]
  cocycle t a b := ξ.cocycle _ _ _

/-- Left translation of a family by a group point. -/
def act (g : T ⟶ G.X) (x : Family ξ T) : Family ξ T where
  val t a := (t ≫ g) * x.val t a
  naturality i t a := by rw [MonObj.comp_mul, x.naturality, Category.assoc]
  cocycle t a b := by rw [x.cocycle t a b, mul_assoc]

/-- The quotient of two families on the universal pair over `T`. -/
private def quot (x y : Family ξ T) : T ⊗ U ⟶ G.X :=
  y.val (fst T U) (snd T U) * (x.val (fst T U) (snd T U))⁻¹

private theorem comp_quot (x y : Family ξ T) (c : V ⟶ T ⊗ U) :
    c ≫ quot x y = y.val (c ≫ fst T U) (c ≫ snd T U) *
      (x.val (c ≫ fst T U) (c ≫ snd T U))⁻¹ := by
  rw [quot, MonObj.comp_mul, GrpObj.comp_inv, x.naturality, y.naturality]

variable [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]

/-- Group points descend along the projection from `T ⊗ U`. -/
private theorem desc_unique (T : Over S) (d : T ⊗ U ⟶ G.X)
    (hd : ∀ {V : Over S} (c₁ c₂ : V ⟶ T ⊗ U), c₁ ≫ fst T U = c₂ ≫ fst T U →
      c₁ ≫ d = c₂ ≫ d) :
    ∃! g : T ⟶ G.X, fst T U ≫ g = d := by
  have hpb : IsPullback (fst T U).left (snd T U).left T.hom U.hom :=
    IsPullback.of_hasPullback T.hom U.hom
  have : Flat (fst T U).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hpb.flip inferInstance
  have : LocallyOfFinitePresentation (fst T U).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation)
      hpb.flip inferInstance
  have : Surjective (fst T U).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) hpb.flip
      inferInstance
  have hY : Presieve.IsSheafFor (yoneda.obj G.X) (Presieve.singleton (fst T U)) :=
    (Presieve.isSheafFor_iff_generate _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fppfTopology S)
        (yoneda.obj G.X) _ (generate_singleton_mem_fppfTopology (fst T U)))
  exact Presieve.isSheafFor_singleton.mp hY d (fun c₁ c₂ h => hd c₁ c₂ h)

theorem act_simplyTransitive (x y : Family ξ T) : ∃! g : T ⟶ G.X, act g x = y := by
  have hd : ∀ {V : Over S} (c₁ c₂ : V ⟶ T ⊗ U), c₁ ≫ fst T U = c₂ ≫ fst T U →
      c₁ ≫ quot x y = c₂ ≫ quot x y := by
    intro V c₁ c₂ h
    rw [comp_quot, comp_quot, h, y.cocycle _ (c₁ ≫ snd T U) (c₂ ≫ snd T U),
      x.cocycle _ (c₁ ≫ snd T U) (c₂ ≫ snd T U)]
    group
  obtain ⟨g, hg, hu⟩ := desc_unique T (quot x y) hd
  have key : ∀ {W : Over S} (t : W ⟶ T) (a : W ⟶ U), (t ≫ g) * x.val t a = y.val t a := by
    intro W t a
    have e := comp_quot x y (lift t a)
    rw [← hg, ← Category.assoc, lift_fst, lift_snd] at e
    rw [e, inv_mul_cancel_right]
  refine ⟨g, Family.ext ?_, fun g' hg' => hu g' ?_⟩
  · funext W t a
    exact key t a
  · have e := congrArg (fun z : Family ξ T => z.val (fst T U) (snd T U)) hg'
    change (fst T U ≫ g') * x.val (fst T U) (snd T U) = y.val (fst T U) (snd T U) at e
    rw [quot, ← e, mul_inv_cancel_right]

variable (ξ) in
/-- Left translation is a simply transitive action on families. -/
def action : PresheafTorsor.Action G (sections ξ) where
  act g x := act g x
  one_act x := by
    apply Family.ext
    funext W t a
    change (t ≫ 1) * x.val t a = x.val t a
    rw [MonObj.comp_one, one_mul]
  mul_act g h x := by
    apply Family.ext
    funext W t a
    change (t ≫ (g * h)) * x.val t a = (t ≫ g) * ((t ≫ h) * x.val t a)
    rw [MonObj.comp_mul, mul_assoc]
  naturality s g x := by
    apply Family.ext
    funext W t a
    change ((t ≫ s) ≫ g) * x.val (t ≫ s) a = (t ≫ s ≫ g) * x.val (t ≫ s) a
    rw [Category.assoc]
  simplyTransitive x y := act_simplyTransitive x y

section Chart

variable {V : Scheme.{u}} (j : V ⟶ S)

variable (ξ) in
/-- The presheaf of families restricted along a morphism to the base. -/
abbrev restricted : (Over V)ᵒᵖ ⥤ Type (u + 1) := (Over.map j).op ⋙ sections ξ

variable (ξ) in
/-- The base-changed group acts on the restricted presheaf. -/
def restrictedAction :
    PresheafTorsor.Action ((GroupScheme.baseChange j).obj G) (restricted ξ j) where
  act {T} g x := (action ξ).act (baseChangePointsEquiv j G T g) x
  one_act {T} x := by rw [map_one, (action ξ).one_act]
  mul_act {T} g h x := by rw [map_mul, (action ξ).mul_act]
  naturality {T T'} a g x := by
    rw [baseChangePointsEquiv_naturality]
    exact (action ξ).naturality ((Over.map j).map a) (baseChangePointsEquiv j G T g) x
  simplyTransitive {T} x y := by
    obtain ⟨g, hg, hu⟩ := (action ξ).simplyTransitive (Z := (Over.map j).obj T) x y
    refine ⟨(baseChangePointsEquiv j G T).symm g, ?_, ?_⟩
    · dsimp only
      rw [MulEquiv.apply_symm_apply]
      exact hg
    · intro k hk
      apply (baseChangePointsEquiv j G T).injective
      rw [MulEquiv.apply_symm_apply]
      exact hu _ hk

omit [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom] in
theorem restricted_isSheaf : Presheaf.IsSheaf (fppfTopology V) (restricted ξ j) :=
  ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) j).obj ⟨sections ξ, isSheaf ξ⟩).property

variable (ξ) in
/-- Over an affine scheme mapping to the base, the restricted families are represented
by the affine torsor of the cocycle on an affine refinement of the cover. -/
theorem localModel [IsAffine V] [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    Nonempty (PresheafTorsor.SmoothAffineModel (restricted ξ j)) := by
  have : Flat (pullback.snd U.hom j) := MorphismProperty.pullback_snd _ _ ‹Flat U.hom›
  have : LocallyOfFinitePresentation (pullback.snd U.hom j) :=
    MorphismProperty.pullback_snd _ _ ‹LocallyOfFinitePresentation U.hom›
  have : Surjective (pullback.snd U.hom j) :=
    MorphismProperty.pullback_snd _ _ ‹Surjective U.hom›
  obtain ⟨C, p, g, hC, hp, hl, hs, hg⟩ :=
    FppfAffineModel.exists_affine_refinement (pullback.snd U.hom j)
  let U' : Over V := Over.mk p
  have : IsAffine U'.left := hC
  have : Flat U'.hom := hp
  have : LocallyOfFinitePresentation U'.hom := hl
  have : Surjective U'.hom := hs
  have : IsAffineHom ((GroupScheme.baseChange j).obj G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom j))
  have : Smooth ((GroupScheme.baseChange j).obj G).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom j))
  let c : (Over.map j).obj U' ⟶ U := Over.homMk (g ≫ pullback.fst U.hom j) (by
    change (g ≫ pullback.fst U.hom j) ≫ U.hom = p ≫ j
    rw [Category.assoc, pullback.condition, ← Category.assoc, hg])
  let x : (restricted ξ j).obj (op U') := (point c : Family ξ ((Over.map j).obj U'))
  exact ⟨FppfAffineModel.smoothAffineModel (restrictedAction ξ j) x
    (fun q => Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent.isSheafFor_singleton
      (restricted_isSheaf j) q)⟩

end Chart

variable (ξ) in
/-- A cocycle on an fppf cover of an arbitrary base, valued in a smooth affine group scheme,
is the cocycle of a point over the cover of a torsor. -/
theorem exists_torsor [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    ∃ (P : FppfTorsor G) (u : U ⟶ P.X),
      ∀ {Z : Over S} (a b : Z ⟶ U), ξ.toFun a b • (b ≫ u) = a ≫ u := by
  let 𝒰 := S.affineOpenCover
  have hs := isSheaf ξ
  let M : PresheafTorsor.SmoothAffineModel (sections ξ) :=
    PresheafTorsor.SmoothAffineModel.zariskiGlue
      (hs.of_le (by
        intro T R hR
        rw [GrothendieckTopology.mem_over_iff] at hR ⊢
        exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _ hR))
      𝒰.openCover (fun i => (localModel ξ (𝒰.f i)).some)
  let E := M.represents
  let u : U ⟶ (M.torsor (action ξ)).X := E.homEquiv.symm (point (𝟙 U))
  refine ⟨M.torsor (action ξ), u, fun {Z} a b => ?_⟩
  apply E.homEquiv.injective
  have hu : ∀ (c : Z ⟶ U), E.homEquiv (c ≫ u) = (point (𝟙 U) : Family ξ U).restrict c := by
    intro c
    rw [E.homEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h1 : E.homEquiv (ξ.toFun a b • (b ≫ u)) =
      (action ξ).act (ξ.toFun a b) (E.homEquiv (b ≫ u)) :=
    (action ξ).representedAction_equivariant E _ _
  rw [h1, hu, hu]
  apply Family.ext
  funext W t c
  change (t ≫ ξ.toFun a b) * ξ.toFun ((t ≫ b) ≫ 𝟙 U) c = ξ.toFun ((t ≫ a) ≫ 𝟙 U) c
  rw [Category.comp_id, Category.comp_id, ← ξ.naturality, ← ξ.cocycle]

end Langlands.GroupScheme.CocycleFppfDescent
