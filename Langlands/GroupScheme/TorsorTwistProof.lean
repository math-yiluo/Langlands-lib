import Langlands.GroupScheme.TorsorTwist
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.GroupScheme.RepresentedPresheafTorsor
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-! # Contracted products via the sheaf of equivariant maps -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.GroupScheme.FppfTorsor
namespace Twist

variable {S : Scheme.{u}} {H G : GroupScheme S}
  (P : FppfTorsor H) (R : FppfTorsor G) [ModObj H.X R.X]

/-- An equivariant map from the twisting torsor to the second torsor,
parametrized by the test scheme `T`. -/
@[ext] structure Family (T : Over S) where
  val : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ P.X) → (W ⟶ R.X)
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
def pair (p : T ⟶ P.X) (r : T ⟶ R.X) : Family P R T where
  val t a := torsorDiff P.isIso_leftSMul (t ≫ p) a • (t ≫ r)
  naturality i t a := by
    rw [ModObj.comp_smul, Category.assoc, Category.assoc, eq_torsorDiff P.isIso_leftSMul
      (x := i ≫ t ≫ p) (y := i ≫ a) (m := i ≫ torsorDiff P.isIso_leftSMul (t ≫ p) a)
      (by rw [← ModObj.comp_smul, torsorDiff_smul])]
  equivariant t h a := by
    rw [← mul_smul, eq_torsorDiff P.isIso_leftSMul (x := t ≫ p) (y := h • a)
      (m := h * torsorDiff P.isIso_leftSMul (t ≫ p) a) (by rw [mul_smul, torsorDiff_smul])]

theorem pair_val (p : T ⟶ P.X) (r : T ⟶ R.X) :
    (pair p r).val (𝟙 T) p = r := by
  change torsorDiff P.isIso_leftSMul (𝟙 T ≫ p) p • (𝟙 T ≫ r) = r
  rw [Category.id_comp, Category.id_comp, ← eq_torsorDiff P.isIso_leftSMul (one_smul _ p),
    one_smul]

/-- Extending a prescribed value and evaluating at `p` are inverse. -/
def pairEquiv (p : T ⟶ P.X) : (T ⟶ R.X) ≃ Family P R T where
  toFun := pair p
  invFun x := x.val (𝟙 T) p
  left_inv := pair_val p
  right_inv _ := Family.ext_at p (pair_val p _)

theorem restrict_pair (i : V ⟶ T) (p : T ⟶ P.X) (r : T ⟶ R.X) :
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
    ∃! r : W ⟶ R.X, ∀ {V : Over S} (i : V ⟶ W) (hi : C (i ≫ t)),
      i ≫ r = (show Family P R V from x (i ≫ t) hi).val (𝟙 V) (i ≫ p) := by
  let a : Presieve.FamilyOfElements (yoneda.obj R.X) (C.pullback t).arrows :=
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
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj R.X)
    _ ((fppfTopology S).pullback_stable t hC) a hc

include hC hx in
private theorem glue_family : ∃! y, x.IsAmalgamation y := by
  let b {W : Over S} (t : W ⟶ T) (p : W ⟶ P.X) : W ⟶ R.X :=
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
    ((Over.map b).op ⋙ sections P R).RepresentableBy ((Over.pullback b).obj R.X) where
  homEquiv {T} := ((Over.mapPullbackAdj b).homEquiv T R.X).symm.trans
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
    change pair (pt T) (((Over.mapPullbackAdj b).homEquiv T R.X).symm (f ≫ g)) =
      (pair (pt T') (((Over.mapPullbackAdj b).homEquiv T' R.X).symm g)).restrict
        ((Over.map b).map f)
    rw [restrict_pair, e, Adjunction.homEquiv_naturality_left_symm]

open CategoryTheory.Limits
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

section Representation

variable [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]

/-- On an affine chart, pull back along the twisting torsor and descend the
affine local model using effective descent of quasi-affine representability. -/
theorem affineChart {U : Scheme.{u}} [IsAffine U] (b : U ⟶ S) :
    ∃ Y : Over U, Nonempty (((Over.map b).op ⋙ sections P R).RepresentableBy Y) := by
  let F := (Over.map b).op ⋙ sections P R
  have hF : Presheaf.IsSheaf (fppfTopology U) F :=
    ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) b).obj
      ⟨sections P R, isSheaf P R⟩).property
  let π := pullback.snd P.X.hom b
  let p : Over.mk (π ≫ b) ⟶ P.X := Over.homMk (pullback.fst P.X.hom b) pullback.condition
  have := P.affine
  have := R.affine
  have : IsAffine (Limits.pullback P.X.hom b) := isAffine_of_isAffineHom π
  have : IsAffine (Limits.pullback R.X.hom (π ≫ b)) :=
    isAffine_of_isAffineHom (pullback.snd R.X.hom (π ≫ b))
  let i : (Over.map (π ≫ b)).op ⋙ sections P R ≅ (Over.map π).op ⋙ F :=
    (Functor.isoWhiskerRight (NatIso.op (Over.mapComp π b)) (sections P R)).symm ≪≫
      Functor.associator (Over.map π).op (Over.map b).op (sections P R)
  let e := (localModel P R (π ≫ b) p).ofIso i
  obtain ⟨Y, f, eY, _⟩ := exists_representableBy_of_baseChange
    (π := π) (F := F) (q' := pullback.snd R.X.hom (π ≫ b)) e hF
  exact ⟨Over.mk f, ⟨eY⟩⟩

/-- The equivariant families form a representable sheaf over the original base. -/
theorem representable : ∃ Y : Over S, Nonempty ((sections P R).RepresentableBy Y) := by
  choose Y hY using fun i => affineChart P R (S.affineCover.f i)
  let e := fun i => (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _)
    (Classical.choice (hY i))
  obtain ⟨Z, ⟨eZ⟩⟩ := LocalRepresentation.exists_representation (isSheaf P R) S.affineCover Y e
  exact ⟨Z, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm eZ⟩⟩

end Representation

variable {P R}

section Action

variable (comm : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (r : T ⟶ R.X),
  h • (g • r) = g • (h • r))

/-- The second action operates pointwise on equivariant maps. -/
def act (g : T ⟶ G.X) (x : Family P R T) : Family P R T where
  val t p := (t ≫ g) • x.val t p
  naturality i t p := by rw [ModObj.comp_smul, Category.assoc, x.naturality]
  equivariant t h p := by rw [x.equivariant, comm]

/-- The unique translation between the values of two families is independent
of the chosen point of `P`, so it descends from `T × P` to `T`. -/
theorem simplyTransitive (x y : Family P R T) :
    ∃! g : T ⟶ G.X, act comm g x = y := by
  let a := fst T P.X
  let b := snd T P.X
  have : EffectiveEpi a.left :=
    inferInstanceAs (EffectiveEpi (pullback.fst T.hom P.X.hom))
  obtain ⟨d, hd, hu⟩ := R.simplyTransitive (x.val a b) (y.val a b)
  have eval {W : Over S} (i : W ⟶ T ⊗ P.X) :
      (i ≫ d) • x.val (i ≫ a) (i ≫ b) = y.val (i ≫ a) (i ≫ b) := by
    rw [← x.naturality, ← y.naturality, ← ModObj.comp_smul, hd]
  have compat {W : Over S} (i j : W ⟶ T ⊗ P.X) (e : i ≫ a = j ≫ a) : i ≫ d = j ≫ d := by
    obtain ⟨h, hh, _⟩ := P.simplyTransitive (i ≫ b) (j ≫ b)
    apply (R.simplyTransitive (x.val (j ≫ a) (j ≫ b)) (y.val (j ≫ a) (j ≫ b))).unique _ (eval j)
    rw [← e, ← hh, x.equivariant, y.equivariant, ← comm, eval]
  obtain ⟨g, hg⟩ := CocycleTorsor.exists_desc a d compat
  refine ⟨g, ?_, ?_⟩
  · apply Family.ext
    funext W t p
    have e := eval (lift t p)
    rw [← hg, ← Category.assoc] at e
    change (t ≫ g) • x.val t p = y.val t p
    simpa only [a, b, lift_fst, lift_snd] using e
  · intro k hk
    apply CocycleTorsor.hom_ext_of_effectiveEpi a
    rw [hg]
    apply hu
    exact congrArg (fun z => Family.val z a b) hk

/-- A natural simply transitive action on the full sheaf. -/
def action : PresheafTorsor.Action G (sections P R) where
  act g x := act comm g x
  one_act := by
    intro T x
    apply Family.ext
    funext W t p
    change (t ≫ (1 : T ⟶ G.X)) • _ = _
    rw [MonObj.comp_one, one_smul]
  mul_act := by
    intro T g h x
    apply Family.ext
    funext W t p
    change (t ≫ (g * h)) • _ = _
    rw [MonObj.comp_mul, mul_smul]
    rfl
  naturality := by
    intro T V i g x
    apply Family.ext
    funext W t p
    change ((t ≫ i) ≫ g) • _ = _
    rw [Category.assoc]
    rfl
  simplyTransitive x y := simplyTransitive comm x y

end Action

section Quotient

variable {Z : Over S} (e : (sections P R).RepresentableBy Z)

/-- The class of `(p,r)` is the equivariant map taking `p` to `r`. -/
def quotient : P.X ⊗ R.X ⟶ Z := e.homEquiv.symm (pair (fst _ _) (snd _ _))

theorem quotient_apply (p : T ⟶ P.X) (r : T ⟶ R.X) :
    e.homEquiv (lift p r ≫ quotient e) = pair p r := by
  have h : e.homEquiv (quotient e) = pair (fst P.X R.X) (snd _ _) :=
    e.homEquiv.apply_symm_apply _
  rw [e.homEquiv_comp, h]
  change (pair (fst _ _) (snd _ _)).restrict (lift p r) = _
  rw [restrict_pair, lift_fst, lift_snd]

theorem invariant (h : T ⟶ H.X) (p : T ⟶ P.X) (r : T ⟶ R.X) :
    lift (h • p) (h • r) ≫ quotient e = lift p r ≫ quotient e := by
  apply e.homEquiv.injective
  rw [quotient_apply, quotient_apply]
  apply Family.ext_at (h • p)
  rw [pair_val, Family.equivariant, pair_val]

/-- Pairing the class with the first projection is an isomorphism, as can
be checked by evaluation on every test. -/
theorem isIso_pair : IsIso (lift (fst P.X R.X) (quotient e)) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  have eta {X Y : Over S} (a : T ⟶ X ⊗ Y) : lift (a ≫ fst _ _) (a ≫ snd _ _) = a := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  constructor
  · intro a b h
    change a ≫ lift _ _ = b ≫ lift _ _ at h
    rw [comp_lift, comp_lift] at h
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    rw [lift_fst, lift_fst] at h₁
    rw [lift_snd, lift_snd, ← eta a, ← eta b, h₁] at h₂
    apply CartesianMonoidalCategory.hom_ext _ _ h₁
    apply (pairEquiv (R := R) (b ≫ fst _ _)).injective
    change pair _ _ = pair _ _
    rw [← quotient_apply e, h₂, quotient_apply]
  · intro z
    let p := z ≫ fst _ _
    obtain ⟨r, hr⟩ := (pairEquiv (R := R) p).surjective (e.homEquiv (z ≫ snd _ _))
    have h : lift p r ≫ quotient e = z ≫ snd _ _ := e.homEquiv.injective
      ((quotient_apply e p r).trans hr)
    refine ⟨lift p r, ?_⟩
    change lift p r ≫ lift _ _ = z
    rw [comp_lift, lift_fst, h]
    exact eta z

/-- The representing scheme becomes `R` over `P`, with the class map as its
second projection. -/
theorem cartesian : IsPullback (pullback.fst P.X.hom R.X.hom) (quotient e).left
    P.X.hom Z.hom := by
  let k := lift (fst P.X R.X) (quotient e)
  have : IsIso k := isIso_pair e
  have : IsIso k.left := inferInstanceAs (IsIso ((Over.forget S).map k))
  refine (IsPullback.of_hasPullback P.X.hom Z.hom).of_iso'
    (asIso k.left) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg CommaMorphism.left (lift_fst (fst P.X R.X) (quotient e))
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg CommaMorphism.left (lift_snd (fst P.X R.X) (quotient e))
  · simp
  · simp

include e in
/-- Descend the three properties of the structure map across the fpqc cover. -/
theorem fppf [IsAffineHom H.X.hom] :
    Flat Z.hom ∧ LocallyOfFinitePresentation Z.hom ∧ Surjective Z.hom := by
  have := P.affine
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) P.X.hom :=
    ⟨⟨P.surjective, P.flat⟩, inferInstance⟩
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat)
      (cartesian e) hp inferInstance,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
      (cartesian e) hp inferInstance,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (cartesian e) hp inferInstance⟩

variable (comm : ∀ {T : Over S} (h : T ⟶ H.X) (g : T ⟶ G.X) (r : T ⟶ R.X),
  h • (g • r) = g • (h • r))

theorem equivariant (g : T ⟶ G.X) (p : T ⟶ P.X) (r : T ⟶ R.X) :
    letI := (action (P := P) (R := R) comm).representedAction e
    lift p (g • r) ≫ quotient e = g • (lift p r ≫ quotient e) := by
  let A := action (P := P) (R := R) comm
  let := A.representedAction e
  apply e.homEquiv.injective
  rw [A.representedAction_equivariant, quotient_apply, quotient_apply]
  apply Family.ext_at p
  change (pair p (g • r)).val (𝟙 T) p = (𝟙 T ≫ g) • (pair p r).val (𝟙 T) p
  rw [pair_val, pair_val, Category.id_comp]

end Quotient
end Twist

/-- Contracting two left torsors along a commuting left action gives a torsor
under the second group. -/
theorem twistedTorsorStatement : TwistedTorsorStatement.{u} := by
  intro S H G _ _ P R _ comm
  obtain ⟨Z, ⟨e⟩⟩ := Twist.representable P R
  obtain ⟨hflat, hlfp, hsurj⟩ := Twist.fppf e
  let A := Twist.action (P := P) (R := R) comm
  let Q : FppfTorsor G :=
    { X := Z
      action := A.representedAction e
      flat := hflat
      lfp := hlfp
      surjective := hsurj
      isIso_leftSMul := A.representedAction_leftSMul_isIso e }
  exact ⟨⟨Q, Twist.quotient e, Twist.invariant e, Twist.isIso_pair e, Twist.equivariant e comm⟩⟩

end Langlands.GroupScheme.FppfTorsor
