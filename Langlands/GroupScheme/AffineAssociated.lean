import Langlands.GroupScheme.TorsorTwist
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.GroupScheme.RepresentedPresheafTorsor
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-! # Affine bundles associated to a torsor -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.FppfTorsor
namespace Associated

variable {S : Scheme.{u}} {H : GroupScheme S}
  (P : FppfTorsor H) (R : Over S) [ModObj H.X R]

/-- An equivariant map from the twisting torsor to a scheme with action,
parametrized by the test scheme `T`. -/
@[ext] structure Family (T : Over S) where
  val : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ P.X) → (W ⟶ R)
  naturality : ∀ {W V : Over S} (i : V ⟶ W) (t : W ⟶ T) (p : W ⟶ P.X),
    i ≫ val t p = val (i ≫ t) (i ≫ p)
  equivariant : ∀ {W : Over S} (t : W ⟶ T) (h : W ⟶ H.X) (p : W ⟶ P.X),
    val t (h • p) = h • val t p

variable {P R} {T V W : Over S}

/-- Reindex the parameter of an equivariant family. -/
def Family.restrict (x : Family P R T) (i : V ⟶ T) : Family P R V where
  val t p := x.val (t ≫ i) p
  naturality j t p := by rw [x.naturality, Category.assoc]
  equivariant t h p := x.equivariant _ h p

variable (P R) in
/-- The presheaf of equivariant maps on the full slice over `S`. -/
def sections : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := Family P R T.unop
  map f := ↾fun x => x.restrict f.unop
  map_id T := by
    ext x : 3
    apply Family.ext
    funext W t p
    exact congrArg (fun k => x.val k p) (Category.comp_id t)
  map_comp f g := by
    ext x : 3
    apply Family.ext
    funext W t p
    exact congrArg (fun k => x.val k p) (Category.assoc t g.unop f.unop).symm

/-- Evaluation at a fixed point detects an equivariant family. -/
theorem Family.ext_at {x y : Family P R T} (p : T ⟶ P.X)
    (e : x.val (𝟙 T) p = y.val (𝟙 T) p) : x = y := by
  apply Family.ext
  funext W t a
  obtain ⟨h, rfl, _⟩ := P.simplyTransitive (t ≫ p) a
  have he := congrArg (t ≫ ·) e
  rw [x.naturality, y.naturality, Category.comp_id] at he
  rw [x.equivariant, y.equivariant, he]

/-- Extend a value at `p` to the unique equivariant family with that value. -/
def pair (p : T ⟶ P.X) (r : T ⟶ R) : Family P R T where
  val t a := torsorDiff P.isIso_leftSMul (t ≫ p) a • (t ≫ r)
  naturality i t a := by
    rw [ModObj.comp_smul, Category.assoc, Category.assoc, eq_torsorDiff P.isIso_leftSMul
      (x := i ≫ t ≫ p) (y := i ≫ a) (m := i ≫ torsorDiff P.isIso_leftSMul (t ≫ p) a)
      (by rw [← ModObj.comp_smul, torsorDiff_smul])]
  equivariant t h a := by
    rw [← mul_smul, eq_torsorDiff P.isIso_leftSMul (x := t ≫ p) (y := h • a)
      (m := h * torsorDiff P.isIso_leftSMul (t ≫ p) a) (by rw [mul_smul, torsorDiff_smul])]

theorem pair_val (p : T ⟶ P.X) (r : T ⟶ R) :
    (pair p r).val (𝟙 T) p = r := by
  change torsorDiff P.isIso_leftSMul (𝟙 T ≫ p) p • (𝟙 T ≫ r) = r
  rw [Category.id_comp, Category.id_comp, ← eq_torsorDiff P.isIso_leftSMul (one_smul _ p),
    one_smul]

/-- Extending a prescribed value and evaluating at `p` are inverse. -/
def pairEquiv (p : T ⟶ P.X) : (T ⟶ R) ≃ Family P R T where
  toFun := pair p
  invFun x := x.val (𝟙 T) p
  left_inv := pair_val p
  right_inv _ := Family.ext_at p (pair_val p _)

theorem restrict_pair (i : V ⟶ T) (p : T ⟶ P.X) (r : T ⟶ R) :
    (pair p r).restrict i = pair (i ≫ p) (i ≫ r) := by
  apply Family.ext_at (i ≫ p)
  change (pair p r).val (𝟙 V ≫ i) (i ≫ p) = _
  rw [Category.id_comp, pair_val]
  simpa only [Category.comp_id, pair_val] using ((pair p r).naturality i (𝟙 T) p).symm

section Gluing

variable {C : Sieve T} (hC : C ∈ fppfTopology S T)
  (x : Presieve.FamilyOfElements (sections P R) C.arrows) (hx : x.Compatible)

private theorem family_congr {f g : V ⟶ T} (hf : C f) (hg : C g) (e : f = g) :
    x f hf = x g hg := by subst g; rfl

include hx in
private theorem family_comp (t : W ⟶ T) (ht : C t) (i : V ⟶ W) (p : V ⟶ P.X) :
    (show Family P R V from x (i ≫ t) (C.downward_closed ht i)).val (𝟙 V) p =
      (show Family P R W from x t ht).val i p := by
  rw [hx.to_sieveCompatible t i ht]
  change (show Family P R W from x t ht).val (𝟙 V ≫ i) p = _
  rw [Category.id_comp]

include hC hx in
private theorem glue_value (t : W ⟶ T) (p : W ⟶ P.X) :
    ∃! r : W ⟶ R, ∀ {V : Over S} (i : V ⟶ W) (hi : C (i ≫ t)),
      i ≫ r = (show Family P R V from x (i ≫ t) hi).val (𝟙 V) (i ≫ p) := by
  let a : Presieve.FamilyOfElements (yoneda.obj R) (C.pullback t).arrows :=
    fun V i hi => (show Family P R V from x (i ≫ t) hi).val (𝟙 V) (i ≫ p)
  have hc : a.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V U i j hi
    let y : Family P R V := x (i ≫ t) hi
    have hj := (C.pullback t).downward_closed hi j
    change (show Family P R U from x ((j ≫ i) ≫ t) hj).val (𝟙 U) ((j ≫ i) ≫ p) =
      j ≫ y.val (𝟙 V) (i ≫ p)
    rw [y.naturality, Category.comp_id, Category.assoc j i p]
    rw [family_congr x hj (C.downward_closed (show C (i ≫ t) from hi) j)
      (Category.assoc j i t)]
    exact family_comp x hx _ hi j _
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj R)
    _ ((fppfTopology S).pullback_stable t hC) a hc

include hC hx in
private theorem glue_family : ∃! y, x.IsAmalgamation y := by
  let b {W : Over S} (t : W ⟶ T) (p : W ⟶ P.X) : W ⟶ R :=
    (glue_value hC x hx t p).exists.choose
  have hb {W : Over S} (t : W ⟶ T) (p : W ⟶ P.X) {V : Over S} (i : V ⟶ W)
      (hi : C (i ≫ t)) : i ≫ b t p =
        (show Family P R V from x (i ≫ t) hi).val (𝟙 V) (i ≫ p) :=
    (glue_value hC x hx t p).exists.choose_spec i hi
  have nat {W V : Over S} (j : V ⟶ W) (t : W ⟶ T) (p : W ⟶ P.X) :
      j ≫ b t p = b (j ≫ t) (j ≫ p) := by
    apply (glue_value hC x hx (j ≫ t) (j ≫ p)).unique _
      (glue_value hC x hx (j ≫ t) (j ≫ p)).exists.choose_spec
    intro U i hi
    have hi' : C ((i ≫ j) ≫ t) := by rw [Category.assoc]; exact hi
    rw [← Category.assoc, hb t p _ hi', Category.assoc i j p,
      family_congr x hi' hi (Category.assoc i j t)]
  have equi {W : Over S} (t : W ⟶ T) (h : W ⟶ H.X) (p : W ⟶ P.X) :
      b t (h • p) = h • b t p := by
    apply (glue_value hC x hx t (h • p)).unique
      (glue_value hC x hx t (h • p)).exists.choose_spec
    intro V i hi
    rw [ModObj.comp_smul, hb t p i hi, ModObj.comp_smul]
    exact ((show Family P R V from x (i ≫ t) hi).equivariant _ _ _).symm
  refine ⟨(⟨b, nat, equi⟩ : Family P R T), ?_, ?_⟩
  · intro W t ht
    apply Family.ext
    funext V i p
    change b (i ≫ t) p = _
    have h := hb (i ≫ t) p (𝟙 V) (by rw [Category.id_comp]; exact C.downward_closed ht i)
    rw [Category.id_comp, Category.id_comp (f := p),
      family_congr x _ (C.downward_closed ht i) (Category.id_comp _)] at h
    exact h.trans (family_comp x hx t ht i p)
  · intro y hy
    apply Family.ext
    funext W t p
    apply (glue_value hC x hx t p).unique _ (glue_value hC x hx t p).exists.choose_spec
    intro V i hi
    rw [← hy _ hi]
    change i ≫ (show Family P R T from y).val t p =
      (show Family P R T from y).val (𝟙 _ ≫ i ≫ t) (i ≫ p)
    rw [Category.id_comp, Family.naturality]

end Gluing

variable (P R)

/-- Glue values in the represented sheaf of `R` on each pullback sieve. -/
theorem isSheaf : Presheaf.IsSheaf (fppfTopology S) (sections P R) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T C hC x hx
  exact glue_family hC x hx

/-- Over a scheme carrying a point of `P`, evaluation identifies the restriction
of the presheaf with the functor of points of the pullback of `R`. -/
def localModel {U : Scheme.{u}} (b : U ⟶ S) (p : Over.mk b ⟶ P.X) :
    ((Over.map b).op ⋙ sections P R).RepresentableBy ((Over.pullback b).obj R) where
  homEquiv {T} := ((Over.mapPullbackAdj b).homEquiv T R).symm.trans
    (pairEquiv (Over.homMk T.hom (V := Over.mk b) (U := (Over.map b).obj T) rfl ≫ p))
  homEquiv_comp := by
    intro T T' f g
    let pt (V : Over U) : (Over.map b).obj V ⟶ P.X :=
      Over.homMk V.hom (V := Over.mk b) (U := (Over.map b).obj V) rfl ≫ p
    have e : pt T = (Over.map b).map f ≫ pt T' := by
      unfold pt
      rw [← Category.assoc]
      congr 1
      exact Over.OverMorphism.ext (Over.w f).symm
    change pair (pt T) (((Over.mapPullbackAdj b).homEquiv T R).symm (f ≫ g)) =
      (pair (pt T') (((Over.mapPullbackAdj b).homEquiv T' R).symm g)).restrict
        ((Over.map b).map f)
    rw [restrict_pair, e, Adjunction.homEquiv_naturality_left_symm]

open CategoryTheory.Limits
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-- Change the base of a representation along the structure map of the torsor. -/
def pullRepresentation {Z : Over S} (e : (sections P R).RepresentableBy Z) :
    ((Over.map P.X.hom).op ⋙ sections P R).RepresentableBy ((Over.pullback P.X.hom).obj Z) where
  homEquiv {T} := ((Over.mapPullbackAdj P.X.hom).homEquiv T Z).symm.trans e.homEquiv
  homEquiv_comp := by
    intro T T' f g
    change e.homEquiv (((Over.mapPullbackAdj P.X.hom).homEquiv T Z).symm (f ≫ g)) = _
    rw [Adjunction.homEquiv_naturality_left_symm, e.homEquiv_comp]
    rfl

/-- The associated bundle is affine over an affine base if both the group
and the space with action are affine over that base. -/
theorem affine [IsAffine S] [IsAffineHom H.X.hom] [IsAffineHom R.hom] :
    ∃ Z : Over S, IsAffine Z.left ∧ Nonempty ((sections P R).RepresentableBy Z) := by
  have := P.affine
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : IsAffine (Limits.pullback R.hom P.X.hom) :=
    isAffine_of_isAffineHom (pullback.snd R.hom P.X.hom)
  let e := localModel P R P.X.hom (𝟙 P.X)
  obtain ⟨Y, f, d, _⟩ := exists_representableBy_of_baseChange
    (π := P.X.hom) (F := sections P R) (q' := pullback.snd R.hom P.X.hom) e (isSheaf P R)
  refine ⟨Over.mk f, ?_, ⟨d⟩⟩
  let i := (pullRepresentation P R d).uniqueUpToIso e
  have hi : IsAffineHom (pullback.snd f P.X.hom) := by
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
    have : IsAffine (Limits.pullback f P.X.hom) :=
      IsAffine.of_isIso (show Limits.pullback f P.X.hom ⟶ Limits.pullback R.hom P.X.hom
        from i.hom.left)
    infer_instance
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by
    set_option backward.isDefEq.respectTransparency false in infer_instance
  have : MorphismProperty.DescendsAlong (@IsAffineHom.{u})
      (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @IsAffineHom
  have : IsAffineHom f := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (IsPullback.of_hasPullback f P.X.hom).flip ⟨⟨P.surjective, P.flat⟩, P.lfp⟩ hi
  exact isAffine_of_isAffineHom f

end Associated
end Langlands.GroupScheme.FppfTorsor
