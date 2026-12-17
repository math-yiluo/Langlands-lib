import Langlands.Ngo.ToralTwistWeyl
import Langlands.Ngo.AffineTwistProof
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent

/-! # Descent of the Weyl group and its action on the Cartan -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}

namespace TwistedSpace

variable {U V Z : Over S} {a : D →* Aut U} {b : D →* Aut V} {c : D →* Aut Z}

open Limits in
set_option backward.isDefEq.respectTransparency false in
/-- Properties local on the target for surjective étale maps pass to a twist. -/
theorem property (B : TwistedSpace ρ a) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Etale ⊓ @Surjective)] (h : P U.hom) : P B.bundle.hom := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let g := Sigma.desc 𝒰.f
  have hg : Etale g := IsZariskiLocalAtSource.sigmaDesc 𝒰.map_prop
  have hs : Surjective g := by
    constructor
    intro y
    obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq y
    exact ⟨Sigma.ι 𝒰.X i x, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Etale ⊓ @Surjective) ⟨hg, hs⟩ ?_
  refine IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover 𝒰.X) fun i => ?_
  change P (pullback.snd (pullback.snd B.bundle.hom g) (Sigma.ι 𝒰.X i))
  have hp := ((IsPullback.of_hasPullback (pullback.snd B.bundle.hom g) (Sigma.ι 𝒰.X i)).flip.paste_vert
    (IsPullback.of_hasPullback B.bundle.hom g).flip).flip
  have hi : Sigma.ι 𝒰.X i ≫ g = 𝒰.f i := Sigma.ι_comp_desc _ _
  rw [hi] at hp
  rw [← hp.isoPullback_hom_snd, P.cancel_left_of_respectsIso]
  let e := B.chartIso (h𝒰 i).some
  change P ((Over.pullback (Over.mk (𝒰.f i)).hom).obj B.bundle).hom
  rw [← Over.w e.inv, P.cancel_left_of_respectsIso]
  exact P.pullback_snd _ _ h

/-- Diagonal action on the product. -/
def diagonal (a : D →* Aut U) (b : D →* Aut V) : D →* Aut (U ⊗ V) :=
  MonoidHom.mk' (fun d => Aut.of ((a d).asIso ⊗ᵢ (b d).asIso)) (by
    intro d e
    rw [map_mul, map_mul]
    apply Aut.ext
    apply Iso.ext
    exact (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- Product of two twists, taking the two coordinates in the same frame. -/
def product (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) : TwistedSpace ρ (diagonal a b) where
  bundle := B.bundle ⊗ C.bundle
  chart s := homEquivToProd.trans
    ((Equiv.prodCongr (B.chart s) (C.chart s)).trans homEquivToProd.symm)
  naturality g s x := by
    change lift (B.chart _ ((g ≫ x) ≫ fst _ _)) (C.chart _ ((g ≫ x) ≫ snd _ _)) =
      g ≫ lift (B.chart s (x ≫ fst _ _)) (C.chart s (x ≫ snd _ _))
    rw [Category.assoc, Category.assoc, B.naturality, C.naturality, comp_lift]
  changeFrame s d x := by
    change lift (B.chart _ (x ≫ fst _ _)) (C.chart _ (x ≫ snd _ _)) =
      lift (B.chart s ((x ≫ ((a d).asIso.hom ⊗ₘ (b d).asIso.hom)) ≫ fst _ _))
        (C.chart s ((x ≫ ((a d).asIso.hom ⊗ₘ (b d).asIso.hom)) ≫ snd _ _))
    rw [B.changeFrame, C.changeFrame, Category.assoc, Category.assoc,
      Category.assoc, tensorHom_fst, Category.assoc, tensorHom_snd]

/-- Descend a binary operation with its formula on arbitrary test points. -/
theorem descendBinary (M : TwistMapStatement.{u,v})
    (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) (E : TwistedSpace ρ c) (p : U ⊗ V ⟶ Z)
    (h : ∀ d, ((a d).asIso.hom ⊗ₘ (b d).asIso.hom) ≫ p = p ≫ (c d).asIso.hom) :
    ∃ q : B.bundle ⊗ C.bundle ⟶ E.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T))
      (x : T ⟶ U) (y : T ⟶ V), lift (B.chart s x) (C.chart s y) ≫ q = E.chart s (lift x y ≫ p) := by
  obtain ⟨q, hq, _⟩ := M (B.product C) E p h
  refine ⟨q, ?_⟩
  intro T s x y
  have eq := hq s (lift x y)
  change lift (B.chart s (lift x y ≫ fst _ _)) (C.chart s (lift x y ≫ snd _ _)) ≫ q = _ at eq
  rwa [lift_fst, lift_snd] at eq

private theorem ext₁ (B : TwistedSpace ρ a) {p q : B.bundle ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ U), B.chart s x ≫ p = B.chart s x ≫ q) :
    p = q := by
  apply ρ.hom_ext
  intro T g s
  obtain ⟨x, rfl⟩ := (B.chart s).surjective g
  exact h s x

private theorem ext₂ (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) {p q : B.bundle ⊗ C.bundle ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ U) (y : T ⟶ V),
      lift (B.chart s x) (C.chart s y) ≫ p = lift (B.chart s x) (C.chart s y) ≫ q) : p = q := by
  apply (B.product C).ext₁
  intro T s g
  exact h s (g ≫ fst _ _) (g ≫ snd _ _)

private theorem ext₃ (B : TwistedSpace ρ a) (C : TwistedSpace ρ b)
    {p q : (B.bundle ⊗ B.bundle) ⊗ C.bundle ⟶ Z}
    (h : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x y : T ⟶ U) (z : T ⟶ V),
      lift (lift (B.chart s x) (B.chart s y)) (C.chart s z) ≫ p =
      lift (lift (B.chart s x) (B.chart s y)) (C.chart s z) ≫ q) : p = q := by
  apply (B.product B).ext₂ C
  intro T s g z
  exact h s (g ≫ fst _ _) (g ≫ snd _ _) z

/-- A twist by group automorphisms inherits a group structure, with multiplicative charts. -/
theorem descendGroup (M : TwistMapStatement.{u,v}) [GrpObj U] (B : TwistedSpace ρ a)
    (h₁ : ∀ d, η[U] ≫ (a d).asIso.hom = η[U])
    (h₂ : ∀ d, ((a d).asIso.hom ⊗ₘ (a d).asIso.hom) ≫ μ[U] = μ[U] ≫ (a d).asIso.hom)
    (h₃ : ∀ d, (a d).asIso.hom ≫ ι[U] = ι[U] ≫ (a d).asIso.hom) :
    ∃ G : GrpObj B.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T)) (x y : T ⟶ U),
      letI := G
      B.chart s (x * y) = B.chart s x * B.chart s y := by
  obtain ⟨e, he, _⟩ := M (unchanged ρ (𝟙_ (Over S))) B η[U] (by
    intro d
    exact (Category.id_comp _).trans (h₁ d).symm)
  change 𝟙_ (Over S) ⟶ B.bundle at e
  obtain ⟨m, hm⟩ := descendBinary M B B B μ[U] h₂
  obtain ⟨i, hi, _⟩ := M B B ι[U] h₃
  have hone {T : Over S} (s : ρ.F.obj (op T)) (k : T ⟶ 𝟙_ (Over S)) :
      k ≫ e = B.chart s 1 := by
    rw [Hom.one_def, toUnit_unique (toUnit T) k]
    exact he s k
  have hmul {T : Over S} (s : ρ.F.obj (op T)) (x y : T ⟶ U) :
      lift (B.chart s x) (B.chart s y) ≫ m = B.chart s (x * y) := hm s x y
  have hinv {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ U) :
      B.chart s x ≫ i = B.chart s x⁻¹ := hi s x
  refine ⟨{ one := e, mul := m, inv := i, one_mul := ?_, mul_one := ?_, mul_assoc := ?_,
            left_inv := ?_, right_inv := ?_ }, fun s x y => (hmul s x y).symm⟩
  · apply ext₂ (unchanged ρ (𝟙_ (Over S))) B
    intro T s k x
    dsimp only [unchanged, Equiv.refl_apply]
    rw [lift_whiskerRight_assoc, hone s, hmul, one_mul, lift_leftUnitor_hom]
  · apply ext₂ B (unchanged ρ (𝟙_ (Over S)))
    intro T s x k
    dsimp only [unchanged, Equiv.refl_apply]
    rw [lift_whiskerLeft_assoc, hone s, hmul, mul_one, lift_rightUnitor_hom]
  · apply ext₃ B B
    intro T s x y z
    rw [lift_whiskerRight_assoc, hmul, hmul, lift_lift_associator_hom_assoc,
      lift_whiskerLeft_assoc, hmul, hmul, mul_assoc]
  · apply ext₁ B
    intro T s x
    rw [← Category.assoc, comp_lift, Category.comp_id, hinv, hmul, inv_mul_cancel,
      ← Category.assoc, hone s]
  · apply ext₁ B
    intro T s x
    rw [← Category.assoc, comp_lift, Category.comp_id, hinv, hmul, mul_inv_cancel,
      ← Category.assoc, hone s]

set_option backward.isDefEq.respectTransparency false in
/-- Equivariant actions descend along multiplicative charts. -/
theorem descendAction (M : TwistMapStatement.{u,v}) [GrpObj U] (B : TwistedSpace ρ a)
    [GrpObj B.bundle]
    (hmul : ∀ {T : Over S} (s : ρ.F.obj (op T)) (x y : T ⟶ U),
      B.chart s (x * y) = B.chart s x * B.chart s y)
    (C : TwistedSpace ρ b) (α : SchemeAction (Grp.mk U) V)
    (h : ∀ d, ((a d).asIso.hom ⊗ₘ (b d).asIso.hom) ≫ α.hom = α.hom ≫ (b d).asIso.hom) :
    ∃ β : SchemeAction (Grp.mk B.bundle) C.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T))
      (x : T ⟶ U) (y : T ⟶ V), β.act (B.chart s x) (C.chart s y) = C.chart s (α.act x y) := by
  obtain ⟨m, hm⟩ := descendBinary M B C C α.hom h
  have hact {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ U) (y : T ⟶ V) :
      lift (B.chart s x) (C.chart s y) ≫ m = C.chart s (α.act x y) := hm s x y
  have hprod {T : Over S} (s : ρ.F.obj (op T)) (x y : T ⟶ U) :
      lift (B.chart s x) (B.chart s y) ≫ μ[B.bundle] = B.chart s (x * y) := (hmul s x y).symm
  refine ⟨{ smul := m, one_smul := ?_, mul_smul := ?_ }, fun s x y => hact s x y⟩
  · change (η[B.bundle] ▷ C.bundle) ≫ m = (λ_ C.bundle).hom
    apply ext₂ (unchanged ρ (𝟙_ (Over S))) C
    intro T s k y
    dsimp only [unchanged, Equiv.refl_apply]
    let e : (T ⟶ U) ≃* (T ⟶ B.bundle) := { B.chart s with map_mul' := hmul s }
    have hone : k ≫ η[B.bundle] = B.chart s 1 := by
      rw [toUnit_unique k (toUnit T)]
      exact (map_one e).symm
    rw [lift_whiskerRight_assoc, hone, hact, SchemeAction.act_one, lift_leftUnitor_hom]
  · change (μ[B.bundle] ▷ C.bundle) ≫ m = (α_ B.bundle B.bundle C.bundle).hom ≫
      B.bundle ◁ m ≫ m
    apply ext₃ B C
    intro T s x y z
    rw [lift_whiskerRight_assoc, hprod, hact, lift_lift_associator_hom_assoc,
      lift_whiskerLeft_assoc, hact, hact, SchemeAction.act_mul]

end TwistedSpace

namespace ToralTwist

open ConstantFinite

variable {G : Type*} [Group G] [Finite G]

/-- An automorphism of the group of labels permutes the summands of the constant scheme. -/
private def permute (S : Scheme.{u}) (e : MulAut G) : Aut (ConstantFinite.space S G) :=
  Aut.of {
    hom := onLabels S e
    inv := onLabels S e.symm
    hom_inv_id := by apply point_ext; intro g; simp
    inv_hom_id := by apply point_ext; intro g; simp }

private def labelAction (S : Scheme.{u}) (r : D →* MulAut G) : D →* Aut (ConstantFinite.space S G) :=
  MonoidHom.mk' (fun d => permute S (r d)) (by
    intro d e
    apply Aut.ext
    apply Iso.ext
    change onLabels S (r (d * e)) = onLabels S (r e) ≫ onLabels S (r d)
    apply point_ext
    intro g
    rw [point_onLabels, point_onLabels_assoc, point_onLabels, map_mul]
    rfl)

private theorem permute_mul (e : MulAut G) :
    (onLabels S e ⊗ₘ onLabels S e) ≫ product S G = product S G ≫ onLabels S e := by
  apply component_ext
  intro g
  apply point_ext
  intro h
  rw [← Category.assoc, comp_lift, comp_point, Category.comp_id, lift_map_assoc,
    point_onLabels, point_onLabels, point_product, ← Category.assoc, comp_lift,
    comp_point, Category.comp_id, point_product_assoc, point_onLabels, map_mul]

private theorem permute_inv (e : MulAut G) :
    onLabels S e ≫ onLabels S (·⁻¹) = onLabels S (·⁻¹) ≫ onLabels S e := by
  apply point_ext
  intro g
  simp

variable {V : Over S}

/-- Extend the action on labels to the whole constant group, by coproducts. -/
@[instance_reducible] private def split (φ : G →* Aut V) : SchemeAction (group S G) V where
  smul := extend (fun g => (φ g).asIso.hom)
  one_smul := extend_unit _ (by rw [map_one]; rfl)
  mul_smul := extend_assoc _ (by intro g h; rw [map_mul]; rfl)

private theorem split_point (φ : G →* Aut V) {T : Over S} (g : G) (x : T ⟶ V) :
    (split φ).act (point T g) x = x ≫ (φ g).asIso.hom :=
  lift_point_extend (fun i => (φ i).asIso.hom) g x

private theorem compatible (r : D →* MulAut G) (b : D →* Aut V) (φ : G →* Aut V)
    (h : ∀ d g, φ (r d g) * b d = b d * φ g) (d : D) :
    ((labelAction S r d).asIso.hom ⊗ₘ (b d).asIso.hom) ≫ (split φ).hom =
      (split φ).hom ≫ (b d).asIso.hom := by
  change (onLabels S (r d) ⊗ₘ (b d).asIso.hom) ≫ extend (fun i => (φ i).asIso.hom) =
    extend (fun i => (φ i).asIso.hom) ≫ (b d).asIso.hom
  apply component_ext
  intro g
  rw [lift_map_assoc, point_onLabels, Category.id_comp, lift_point_extend,
    lift_point_extend_assoc, Category.id_comp]
  exact congrArg (fun z : Aut V => z.asIso.hom) (h d g)

private theorem groupLaws (M : TwistMapStatement.{u,v}) (r : D →* MulAut G)
    (B : TwistedSpace ρ (labelAction S r)) :
    ∃ H : GrpObj B.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T))
      (x y : T ⟶ (group S G).X), letI := H
      B.chart s (x * y) = B.chart s x * B.chart s y := by
  apply TwistedSpace.descendGroup M B
  · intro d
    change point _ (1 : G) ≫ onLabels S (r d) = point _ (1 : G)
    rw [point_onLabels, map_one]
  · exact fun d => permute_mul (r d)
  · exact fun d => permute_inv (r d)

end ToralTwist

attribute [local instance] finite_weylGroup

open ToralTwist ConstantFinite in
set_option backward.isDefEq.respectTransparency false in
/-- Apply descent to the Weyl action, with the transition given by conjugation. -/
theorem toralTwistWeyl : ToralTwistWeylStatement.{u,v,w,z} := by
  intro R _ X _ I _ Y _ P S f D _ ρ a A
  let r := weylAction a
  let V := (Over.pullback f).obj (toralSpace R X)
  let t : P.Aut →* Aut V := ((Over.pullback f).mapAut _).comp (toralSpaceTransport R P)
  let φ : P.weylGroup →* Aut V := t.comp P.weylGroup.subtype
  have compat (d : D) (w : P.weylGroup) :
      φ (r d w) * relativeSpaceAction f a d = relativeSpaceAction f a d * φ w := by
    change t (weylAction a d w).val * t (a d) = t (a d) * t w.val
    rw [← map_mul, ← map_mul, weylAction_val, inv_mul_cancel_right]
  have hf : IsFinite (ConstantFinite.space S P.weylGroup).hom := group_finite S P.weylGroup
  have he : Etale (ConstantFinite.space S P.weylGroup).hom := group_etale S P.weylGroup
  obtain ⟨B, _⟩ := affineTwist ρ (labelAction S r)
  obtain ⟨L, hL⟩ := groupLaws twistMap r B
  let := L
  obtain ⟨α, hα⟩ := TwistedSpace.descendAction twistMap B hL A.space (split φ)
    (compatible r (relativeSpaceAction f a) φ compat)
  let : MorphismProperty.DescendsAlong (@Etale.{u}) (@Etale ⊓ @Surjective) :=
    Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent.descendsAlong_etale_surjective _
  refine ⟨{ group := Grp.mk B.bundle
            finite := B.property (@IsFinite) hf
            etale := B.property (@Etale) he
            chart := fun s => { B.chart s with map_mul' := hL s }
            naturality := fun g s w => (B.naturality g s w).symm
            changeFrame := ?_
            action := α
            action_chart := ?_ }⟩
  · intro T s d w
    refine (B.changeFrame s d (point T w)).trans ?_
    exact congrArg (B.chart s) (point_onLabels T (r d) w)
  · intro T s w x
    refine (hα s (point T w) x).trans ?_
    exact congrArg (A.space.chart s) (split_point φ w x)


end Langlands.Ngo
