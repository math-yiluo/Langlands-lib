import Langlands.Ngo.ToralTwistDilation
import Langlands.Ngo.ToralDilationProof
import Langlands.Ngo.EtaleTwistMapProof
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Descent of scalar dilation on the toral cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

namespace ToralTwist

variable {S : Scheme.{u}} {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X]
  {I : Type w} {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y} [Finite I]

@[instance_reducible] private def conjugate {V : Over S} (e : V ≅ V) (α : SchemeAction (Gm S).toGrp V) :
    SchemeAction (Gm S).toGrp V :=
  schemeActionOfPointLaws (H := (Gm S).toGrp)
    ((Gm S).X ◁ e.hom ≫ α.hom ≫ e.inv)
    (by
      intro T x
      rw [lift_whiskerLeft_assoc, ← Category.assoc]
      change α.act 1 (x ≫ e.hom) ≫ e.inv = x
      rw [α.act_one, Category.assoc, e.hom_inv_id, Category.comp_id])
    (by
      intro T t t' x
      simp only [lift_whiskerLeft_assoc]
      simp only [← Category.assoc]
      change α.act (t * t') (x ≫ e.hom) ≫ e.inv =
        α.act t ((α.act t' (x ≫ e.hom) ≫ e.inv) ≫ e.hom) ≫ e.inv
      rw [α.act_mul, Category.assoc _ e.inv, e.inv_hom_id, Category.comp_id])

private lemma conjugate_act {V T : Over S} (e : V ≅ V) (α : SchemeAction (Gm S).toGrp V)
    (t : T ⟶ (Gm S).X) (x : T ⟶ V) :
    (conjugate e α).act t x = α.act t (x ≫ e.hom) ≫ e.inv := by
  change lift t x ≫ (Gm S).X ◁ e.hom ≫ α.hom ≫ e.inv = _
  rw [lift_whiskerLeft_assoc, ← Category.assoc]
  rfl

section Split

variable (δ : ToralDilation R P) (d : P.Aut)

omit [Finite I] in
private lemma space_comp {B : Type u} [CommRing B] [Algebra R B]
    (x : toralAlgebra R X →ₐ[R] B) :
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op ≫
      (toralSpaceTransport R P d).asIso.hom =
    (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom (x.comp (toralTransport R P d⁻¹))).op := by
  exact ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralTransport R P d⁻¹)).op).symm

private lemma base_eval_comp {B : Type u} [CommRing B] [Algebra R B]
    (x : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) ⟶ toralBase R P) :
    (toralBasePoints R P B).symm (x ≫ (toralBaseTransport R P d).asIso.hom)
        (rootDiscriminant R P) = (toralBasePoints R P B).symm x (rootDiscriminant R P) := by
  obtain ⟨c, rfl⟩ := (toralBasePoints R P B).surjective x
  have hc : toralBasePoints R P B c ≫ (toralBaseTransport R P d).asIso.hom =
      toralBasePoints R P B (c.comp (invariantTransport R P d⁻¹)) := by
    exact ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom c).op
      (CommAlgCat.ofHom (invariantTransport R P d⁻¹)).op).symm
  rw [hc, Equiv.symm_apply_apply, Equiv.symm_apply_apply, AlgHom.comp_apply,
    invariantTransport_discriminant]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating by transport preserves the character formula, the cover and the weight. -/
private def transported : ToralDilation R P where
  spaceAction := conjugate (toralSpaceTransport R P d).asIso δ.spaceAction
  baseAction := conjugate (toralBaseTransport R P d).asIso δ.baseAction
  linear B _ _ t x := by
    rw [conjugate_act, space_comp, δ.linear, dilateToralPoint_transport,
      ← space_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  equivariant t x := by
    rw [conjugate_act, conjugate_act]
    apply (cancel_mono (toralBaseTransport R P d).asIso.hom).mp
    rw [Category.assoc, ← toralSpaceTransport_cover, ← Category.assoc, Category.assoc _
      (toralSpaceTransport R P d).asIso.inv, Iso.inv_hom_id, Category.comp_id,
      Category.assoc _ (toralBaseTransport R P d).asIso.inv, Iso.inv_hom_id, Category.comp_id,
      δ.equivariant, Category.assoc, toralSpaceTransport_cover, ← Category.assoc x]
  weight B _ _ t c := by
    rw [conjugate_act, ← base_eval_comp d (_ ≫ (toralBaseTransport R P d).asIso.inv),
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨b, hb⟩ := (toralBasePoints R P B).surjective
      (toralBasePoints R P B c ≫ (toralBaseTransport R P d).asIso.hom)
    rw [← hb, δ.weight]
    have h := base_eval_comp d (toralBasePoints R P B c)
    rw [← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    rw [h]

private theorem transported_eq : transported δ d = δ :=
  (toralDilation R X I Y P).2.elim _ _

private theorem space_commute {T : Over (Spec (CommRingCat.of R))}
    (t : T ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : T ⟶ toralSpace R X) :
    δ.spaceAction.act t (x ≫ (toralSpaceTransport R P d).asIso.hom) =
      δ.spaceAction.act t x ≫ (toralSpaceTransport R P d).asIso.hom := by
  have h := congrArg (fun e : ToralDilation R P => e.spaceAction.act t x) (transported_eq δ d)
  change (conjugate _ _).act _ _ = _ at h
  rw [conjugate_act] at h
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem base_commute {T : Over (Spec (CommRingCat.of R))}
    (t : T ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : T ⟶ toralBase R P) :
    δ.baseAction.act t (x ≫ (toralBaseTransport R P d).asIso.hom) =
      δ.baseAction.act t x ≫ (toralBaseTransport R P d).asIso.hom := by
  have h := congrArg (fun e : ToralDilation R P => e.baseAction.act t x) (transported_eq δ d)
  change (conjugate _ _).act _ _ = _ at h
  rw [conjugate_act] at h
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Split

variable {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

section Product

variable {V : Over S} {b : D →* Aut V} (H : Over S) (B : TwistedSpace ρ b)

/-- Product with a scheme on which the frame changes act trivially. -/
private def withParameter : TwistedSpace ρ (((tensorLeft H).mapAut V).comp b) where
  bundle := H ⊗ B.bundle
  chart {T} s :=
    { toFun x := lift (x ≫ fst H V) (B.chart s (x ≫ snd H V))
      invFun x := lift (x ≫ fst H B.bundle) ((B.chart s).symm (x ≫ snd H B.bundle))
      left_inv x := by
        simp only [lift_fst, lift_snd, Equiv.symm_apply_apply, ← comp_lift, lift_fst_snd]
        exact Category.comp_id x
      right_inv x := by
        simp only [lift_fst, lift_snd, Equiv.apply_symm_apply, ← comp_lift, lift_fst_snd,
          Category.comp_id] }
  naturality g s x := by
    change lift ((g ≫ x) ≫ fst H V) (B.chart _ ((g ≫ x) ≫ snd H V)) =
      g ≫ lift (x ≫ fst H V) (B.chart s (x ≫ snd H V))
    rw [comp_lift, ← B.naturality, Category.assoc, Category.assoc]
  changeFrame s d x := by
    change lift (x ≫ fst H V) (B.chart _ (x ≫ snd H V)) =
      lift ((x ≫ H ◁ (b d).asIso.hom) ≫ fst H V)
        (B.chart s ((x ≫ H ◁ (b d).asIso.hom) ≫ snd H V))
    simp only [B.changeFrame, Category.assoc, whiskerLeft_fst, whiskerLeft_snd]

private lemma withParameter_chart {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ H) (x : T ⟶ V) :
    (withParameter H B).chart s (lift t x) = lift t (B.chart s x) := by
  change lift (lift t x ≫ fst H V) (B.chart s (lift t x ≫ snd H V)) = _
  rw [lift_fst, lift_snd]

end Product

variable {f : S ⟶ Spec (CommRingCat.of R)}

section Relative

variable {V : Over (Spec (CommRingCat.of R))}
  (α : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp V)
  {U T : Over S}

private lemma relative_natural (g : U ⟶ T) (t : T ⟶ (Gm S).X)
    (x : T ⟶ (Over.pullback f).obj V) :
    g ≫ relativeAct α t x = relativeAct α (g ≫ t) (g ≫ x) := by
  unfold relativeAct
  rw [← Adjunction.homEquiv_naturality_left, α.naturality,
    Adjunction.homEquiv_naturality_left_symm]
  congr 2
  apply (Gm.pointsEquiv _ _).injective
  rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    Gm.pointsEquiv_naturality]
  rfl

private lemma relative_one (x : T ⟶ (Over.pullback f).obj V) : relativeAct α 1 x = x := by
  unfold relativeAct
  rw [map_one, map_one, α.act_one, Equiv.apply_symm_apply]

private lemma relative_mul (t t' : T ⟶ (Gm S).X) (x : T ⟶ (Over.pullback f).obj V) :
    relativeAct α (t * t') x = relativeAct α t (relativeAct α t' x) := by
  unfold relativeAct
  rw [map_mul, map_mul, α.act_mul, Equiv.symm_apply_apply]

private def relativeHom (f : S ⟶ Spec (CommRingCat.of R)) :
    (Gm S).X ⊗ (Over.pullback f).obj V ⟶ (Over.pullback f).obj V :=
  relativeAct α (fst _ _) (snd _ _)

private lemma relativeHom_apply (t : T ⟶ (Gm S).X) (x : T ⟶ (Over.pullback f).obj V) :
    lift t x ≫ relativeHom α f = relativeAct α t x := by
  rw [relativeHom, relative_natural, lift_fst, lift_snd]

private lemma relative_commute (e : V ⟶ V)
    (h : ∀ {W : Over (Spec (CommRingCat.of R))}
      (t : W ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : W ⟶ V),
      α.act t (x ≫ e) = α.act t x ≫ e) :
    (Gm S).X ◁ (Over.pullback f).map e ≫ relativeHom α f =
      relativeHom α f ≫ (Over.pullback f).map e := by
  unfold relativeHom
  rw [relative_natural, whiskerLeft_fst, whiskerLeft_snd]
  unfold relativeAct
  rw [Adjunction.homEquiv_naturality_right_symm, h, Adjunction.homEquiv_naturality_right]

end Relative

/-- Descend the morphism on the product and check the action laws in frames. -/
private theorem descend (M : TwistMapStatement.{u,v})
    {V : Over (Spec (CommRingCat.of R))} {b : D →* Aut V}
    (B : TwistedSpace ρ (((Over.pullback f).mapAut V).comp b))
    (α : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp V)
    (h : ∀ (d : D) {W : Over (Spec (CommRingCat.of R))}
      (t : W ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : W ⟶ V),
      α.act t (x ≫ (b d).asIso.hom) = α.act t x ≫ (b d).asIso.hom) :
    ∃ β : SchemeAction (Gm S).toGrp B.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T))
      (t : T ⟶ (Gm S).X) (x : T ⟶ (Over.pullback f).obj V),
      β.act t (B.chart s x) = B.chart s (relativeAct α t x) := by
  obtain ⟨q, hq, _⟩ := M (withParameter (Gm S).X B) B (relativeHom α f)
    (fun d => relative_commute α _ (h d))
  change (Gm S).X ⊗ B.bundle ⟶ B.bundle at q
  have hc : ∀ {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X)
      (x : T ⟶ (Over.pullback f).obj V),
      lift t (B.chart s x) ≫ q = B.chart s (relativeAct α t x) := by
    intro T s t x
    have he := hq s (lift t x)
    rw [withParameter_chart, relativeHom_apply] at he
    exact he
  refine ⟨schemeActionOfPointLaws (H := (Gm S).toGrp) q ?_ ?_, hc⟩
  · intro T x
    apply ρ.hom_ext
    intro U g s
    rw [← Category.assoc, comp_lift, MonObj.comp_one]
    obtain ⟨z, hz⟩ := (B.chart s).surjective (g ≫ x)
    rw [← hz, hc, relative_one]
  · intro T t t' x
    apply ρ.hom_ext
    intro U g s
    simp only [← Category.assoc, comp_lift, MonObj.comp_mul]
    obtain ⟨z, hz⟩ := (B.chart s).surjective (g ≫ x)
    rw [← hz, hc, hc, hc, relative_mul]

section Functions

private def asMap {T : Over S} (a : Γ(T.left, ⊤)) :
    T ⟶ Over.mk (𝔸(PUnit.{u+1}; S) ↘ S) :=
  Over.homMk (AffineSpace.homOfVector T.hom (fun _ => a)) (AffineSpace.homOfVector_over _ _)

private lemma asMap_injective {T : Over S} : Function.Injective (asMap (T := T)) := by
  intro a b h
  have e : AffineSpace.homOfVector T.hom (fun _ : PUnit.{u+1} => a) =
      AffineSpace.homOfVector T.hom (fun _ : PUnit.{u+1} => b) := congrArg CommaMorphism.left h
  have h' := AffineSpace.homOfVector_appTop_coord T.hom (fun _ : PUnit.{u+1} => a) PUnit.unit
  rw [e, AffineSpace.homOfVector_appTop_coord] at h'
  exact h'.symm

private lemma asMap_ext {T U : Over S} {a b : Γ(T.left, ⊤)} (g : U ⟶ T)
    (h : g.left.appTop a = g.left.appTop b) : g ≫ asMap a = g ≫ asMap b := by
  ext1
  apply AffineSpace.hom_ext
  · exact (Over.w _).trans (Over.w _).symm
  · intro i
    simp only [asMap, Over.comp_left, Over.homMk_left, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, h]

end Functions

section Weight

private def splitValue {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ toralBase R P) :
    Γ(T.left, ⊤) :=
  (x.left ≫ (discriminantMap R P).left).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X)

private lemma splitValue_pull {T U : Over (Spec (CommRingCat.of R))} (g : U ⟶ T)
    (x : T ⟶ toralBase R P) : g.left.appTop (splitValue x) = splitValue (g ≫ x) := by
  rw [splitValue, splitValue, Over.comp_left, Category.assoc]
  rfl

private lemma spec_pull {A B : CommRingCat.{u}} (φ : A ⟶ B) (z : A) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv z) = (Scheme.ΓSpecIso B).inv (φ z) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) z).symm

set_option backward.isDefEq.respectTransparency false in
private lemma splitValue_affine {B : Type u} [CommRing B] [Algebra R B]
    (x : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) ⟶ toralBase R P) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom (splitValue x) =
      (toralBasePoints R P B).symm x (rootDiscriminant R P) := by
  obtain ⟨c, rfl⟩ := (toralBasePoints R P B).surjective x
  rw [Equiv.symm_apply_apply]
  let φ := CommRingCat.ofHom (Polynomial.aeval (R := R) (rootDiscriminant R P)).toRingHom
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
    ((Spec.map (CommRingCat.ofHom c.toRingHom)).appTop ((Spec.map φ).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X))) = _
  rw [spec_pull, spec_pull, Iso.inv_hom_id_apply]
  change c (Polynomial.aeval (rootDiscriminant R P) (Polynomial.X : Polynomial R)) = _
  rw [Polynomial.aeval_X]

set_option backward.isDefEq.respectTransparency false in
private lemma affine_weight (δ : ToralDilation R P) (B : Type u) [CommRing B] [Algebra R B]
    (t : specOver (R := R) B ⟶ (Gm (Spec (CommRingCat.of R))).X)
    (x : specOver (R := R) B ⟶ toralBase R P) :
    splitValue (δ.baseAction.act t x) =
      (Gm.pointsEquiv _ _ t).val ^ Nat.card I * splitValue x := by
  let A := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B))
  let e := Gm.affinePointsEquiv (R := CommRingCat.of B) A.hom
  obtain ⟨c, rfl⟩ := (toralBasePoints R P B).surjective x
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom).injective
  rw [map_mul, map_pow, splitValue_affine, splitValue_affine, Equiv.symm_apply_apply]
  have h := δ.weight B (e t) c
  rw [show (Gm.affinePointsEquiv (R := CommRingCat.of B) A.hom).symm (e t) = t from
    e.symm_apply_apply t] at h
  exact h

/-- The split weight identity extends from algebra points to all test schemes. -/
private lemma split_weight (δ : ToralDilation R P) {T : Over (Spec (CommRingCat.of R))}
    (t : T ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : T ⟶ toralBase R P) :
    splitValue (δ.baseAction.act t x) =
      (Gm.pointsEquiv _ _ t).val ^ Nat.card I * splitValue x := by
  apply asMap_injective
  apply over_hom_ext (R := R)
  intro B _ _ g
  apply asMap_ext
  rw [splitValue_pull, SchemeAction.naturality, affine_weight δ B, Gm.pointsEquiv_naturality,
    map_mul, map_pow, splitValue_pull]
  rfl

variable {a : D →* P.Aut} (A : ToralTwist f ρ a)

private lemma value_pull {T U : Over S} (g : U ⟶ T) (x : T ⟶ A.base.bundle) :
    g.left.appTop (A.value x) = A.value (g ≫ x) := by
  rw [value, value, Over.comp_left, Category.assoc]
  rfl

private lemma value_chart {T : Over S} (s : ρ.F.obj (op T))
    (x : T ⟶ (Over.pullback f).obj (toralBase R P)) :
    A.value (A.base.chart s x) =
      splitValue (((Over.mapPullbackAdj f).homEquiv T (toralBase R P)).symm x) := by
  have h : (A.base.chart s x).left ≫ A.discriminant.left =
      x.left ≫ ((Over.pullback f).map (discriminantMap R P)).left :=
    congrArg CommaMorphism.left (A.discriminant_chart s x)
  have eq : (A.base.chart s x).left ≫ A.discriminant.left ≫ Limits.pullback.fst _ _ =
      (x.left ≫ Limits.pullback.fst _ _) ≫ (discriminantMap R P).left := by
    rw [← Category.assoc, h, Category.assoc]
    change x.left ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
    rw [Limits.pullback.lift_fst, Category.assoc]
  rw [value, eq]
  rfl

private theorem twist_weight (δ : ToralDilation R P) (β : SchemeAction (Gm S).toGrp A.base.bundle)
    (hc : ∀ {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X)
      (x : T ⟶ (Over.pullback f).obj (toralBase R P)),
      β.act t (A.base.chart s x) = A.base.chart s (relativeAct δ.baseAction t x))
    {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ A.base.bundle) :
    A.value (β.act t x) = (Gm.pointsEquiv S T t).val ^ Nat.card I * A.value x := by
  apply asMap_injective
  apply ρ.hom_ext
  intro U g s
  apply asMap_ext
  rw [value_pull, β.naturality, map_mul, map_pow, value_pull]
  obtain ⟨y, hy⟩ := (A.base.chart s).surjective (g ≫ x)
  rw [← hy, hc, value_chart, value_chart, relativeAct, Equiv.symm_apply_apply,
    split_weight, MulEquiv.apply_symm_apply, Gm.pointsEquiv_naturality]
  rfl

end Weight

private theorem exists_dilation (M : TwistMapStatement.{u,v}) {a : D →* P.Aut}
    (A : ToralTwist f ρ a) (δ : ToralDilation R P) : Nonempty (A.Dilation δ) := by
  obtain ⟨α, hα⟩ := descend M (f := f) (b := (toralSpaceTransport R P).comp a)
    A.space δ.spaceAction (fun d => space_commute δ (a d))
  obtain ⟨β, hβ⟩ := descend M (f := f) (b := (toralBaseTransport R P).comp a)
    A.base δ.baseAction (fun d => base_commute δ (a d))
  exact ⟨⟨α, β, hα, hβ, twist_weight A δ β hβ⟩⟩

end ToralTwist

/-- Compatible scalar actions descend through any specified toral twist. -/
theorem toralTwistDilation : ToralTwistDilationStatement.{u,v,w,z} := by
  intro R _ X _ I _ Y _ P S f D _ ρ a A δ
  exact ToralTwist.exists_dilation twistMap A δ

end Langlands.Ngo
