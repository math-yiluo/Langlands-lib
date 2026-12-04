import Langlands.Geometry.Analytic.SemilinearCompactProbeSheaves

/-! # Postcomposition of varying-field quasi-étale test objects

For an arrow `f : X ⟶ Y` of spaces over varying fields such that postcomposition
with `f` preserves and reflects `varyingFieldQuasiEtale`, postcomposition is a
continuous and cocontinuous functor between the compact-probe quasi-étale sites.
For an equivariant `f` it lifts to the twisted sites, and restriction along it
pulls sheaves and smooth semilinear quasi-étale `G`-sheaves back from `Y` to `X`.
-/

noncomputable section

open CategoryTheory Opposite Langlands.Sheaf.Equivariant

universe w u v z

namespace Langlands.Analytic.SpaceOverField

variable {X Y : SpaceOverField.{u, v}}

/-- Postcomposition with `f` sends quasi-étale test arrows into `X` to quasi-étale
test arrows into `Y`, and an arrow into `X` is quasi-étale as soon as its
composite with `f` is. -/
structure QuasiEtaleTransfer (f : X ⟶ Y) : Prop where
  comp : ∀ ⦃W : SpaceOverField.{u, v}⦄ (a : W ⟶ X), varyingFieldQuasiEtale a →
    varyingFieldQuasiEtale (a ≫ f)
  cancel : ∀ ⦃W : SpaceOverField.{u, v}⦄ (a : W ⟶ X), varyingFieldQuasiEtale (a ≫ f) →
    varyingFieldQuasiEtale a

variable {f : X ⟶ Y} (hf : QuasiEtaleTransfer f)

/-- Compose the structure arrow of a quasi-étale test object over `X` with `f`. -/
def quasiEtalePostcompose : VaryingFieldQuasiEtaleSite X ⥤ VaryingFieldQuasiEtaleSite Y where
  obj U := MorphismProperty.Over.mk ⊤ (U.hom ≫ f) (hf.comp U.hom U.prop)
  map {U V} g := MorphismProperty.Over.homMk g.left (by
    change g.left ≫ V.hom ≫ f = U.hom ≫ f
    rw [MorphismProperty.Over.w_assoc])
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

@[simp]
theorem quasiEtalePostcompose_obj_left (U : VaryingFieldQuasiEtaleSite X) :
    ((quasiEtalePostcompose hf).obj U).left = U.left := rfl

@[simp]
theorem quasiEtalePostcompose_map_left {U V : VaryingFieldQuasiEtaleSite X} (g : U ⟶ V) :
    ((quasiEtalePostcompose hf).map g).left = g.left := rfl

instance : (quasiEtalePostcompose hf).Faithful where
  map_injective {U V} _ _ h := MorphismProperty.Over.Hom.ext
    (congrArg (fun k : (quasiEtalePostcompose hf).obj U ⟶ (quasiEtalePostcompose hf).obj V =>
      k.left) h)

variable {U : VaryingFieldQuasiEtaleSite X} {V : VaryingFieldQuasiEtaleSite Y}

/-- An arrow over `Y` into the image of a test object over `X` makes its source
a test object over `X`, by the cancellation property of `f`. -/
def quasiEtaleLift (k : V ⟶ (quasiEtalePostcompose hf).obj U) : VaryingFieldQuasiEtaleSite X :=
  MorphismProperty.Over.mk ⊤ (k.left ≫ U.hom) (hf.cancel _ (by
    have h : (k.left ≫ U.hom) ≫ f = V.hom :=
      (Category.assoc _ _ _).trans (MorphismProperty.Over.w k)
    exact h ▸ V.prop))

/-- The lifted test object maps to the original one by the given arrow. -/
def quasiEtaleLiftHom (k : V ⟶ (quasiEtalePostcompose hf).obj U) : quasiEtaleLift hf k ⟶ U :=
  MorphismProperty.Over.homMk k.left rfl

/-- The image of the lifted test object is the source of the arrow. -/
def quasiEtaleLiftIso (k : V ⟶ (quasiEtalePostcompose hf).obj U) :
    (quasiEtalePostcompose hf).obj (quasiEtaleLift hf k) ≅ V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = (k.left ≫ U.hom) ≫ f
    exact (Category.id_comp _).trans
      ((MorphismProperty.Over.w k).symm.trans (Category.assoc _ _ _).symm))

@[reassoc]
theorem quasiEtaleLiftIso_hom_comp (k : V ⟶ (quasiEtalePostcompose hf).obj U) :
    (quasiEtaleLiftIso hf k).hom ≫ k = (quasiEtalePostcompose hf).map (quasiEtaleLiftHom hf k) :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- Postcomposition preserves compatible families: two arrows into images that
agree after the image arrows lift to the same test object over `X`. -/
theorem quasiEtalePostcompose_compatiblePreserving :
    CompatiblePreserving.{w} (varyingFieldQuasiEtaleTopology Y) (quasiEtalePostcompose hf) := by
  constructor
  intro ℱ Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ he
  let e := quasiEtaleLiftIso hf f₁
  have hl : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left :=
    congrArg (fun k : W ⟶ (quasiEtalePostcompose hf).obj Z => k.left) he
  let h₁ : quasiEtaleLift hf f₁ ⟶ Y₁ := quasiEtaleLiftHom hf f₁
  let h₂ : quasiEtaleLift hf f₁ ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left (by
    change f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom
    exact (congrArg (f₂.left ≫ ·) (MorphismProperty.Over.w g₂).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.hom) hl.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (f₁.left ≫ ·) (MorphismProperty.Over.w g₁))))))
  have hh : h₁ ≫ g₁ = h₂ ≫ g₂ := MorphismProperty.Over.Hom.ext hl
  have e₁ : (quasiEtalePostcompose hf).map h₁ = e.hom ≫ f₁ :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  have e₂ : (quasiEtalePostcompose hf).map h₂ = e.hom ≫ f₂ :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  apply (ℱ.obj.mapIso e.op).toEquiv.injective
  simp only [Iso.op_hom, Iso.toEquiv_fun, Functor.mapIso_hom, ← Functor.map_comp_apply,
    ← op_comp]
  rw [← e₁, ← e₂]
  exact hx h₁ h₂ hg₁ hg₂ hh

/-- Postcomposition sends compact-probe covering sieves to covering sieves. -/
theorem quasiEtalePostcompose_coverPreserving :
    CoverPreserving (varyingFieldQuasiEtaleTopology X) (varyingFieldQuasiEtaleTopology Y)
      (quasiEtalePostcompose hf) where
  cover_preserve {U S} hS := by
    intro C g hC
    obtain ⟨n, V, p, hV, hpS, hp⟩ := hS (quasiEtaleLiftHom hf g) hC
    refine ⟨n, fun i => (quasiEtalePostcompose hf).obj (V i),
      fun i => (quasiEtalePostcompose hf).map (p i) ≫ (quasiEtaleLiftIso hf g).hom, hV,
      fun i => ?_, fun y => ?_⟩
    · refine ⟨V i, p i ≫ quasiEtaleLiftHom hf g, 𝟙 _, hpS i, ?_⟩
      rw [Category.id_comp, Functor.map_comp, Category.assoc, quasiEtaleLiftIso_hom_comp]
    · obtain ⟨i, z, hz⟩ := hp y
      refine ⟨i, z, ?_⟩
      have hmap : (varyingFieldQuasiEtaleSpaces Y).map
          ((quasiEtalePostcompose hf).map (p i) ≫ (quasiEtaleLiftIso hf g).hom) =
            (varyingFieldQuasiEtaleSpaces X).map (p i) := by
        change underlyingSpaceFunctor.map ((p i).left ≫ 𝟙 _) = underlyingSpaceFunctor.map (p i).left
        rw [Category.comp_id]
      rw [hmap]
      exact hz

/-- Postcomposition is continuous for the compact-probe topologies. -/
instance quasiEtalePostcompose_isContinuous :
    (quasiEtalePostcompose hf).IsContinuous (varyingFieldQuasiEtaleTopology X)
      (varyingFieldQuasiEtaleTopology Y) :=
  Functor.isContinuous_of_coverPreserving (quasiEtalePostcompose_compatiblePreserving hf)
    (quasiEtalePostcompose_coverPreserving hf)

/-- Postcomposition is cocontinuous: a covering sieve on the image of a test
object restricts along the lifts of its compact probes. -/
instance quasiEtalePostcompose_isCocontinuous :
    (quasiEtalePostcompose hf).IsCocontinuous (varyingFieldQuasiEtaleTopology X)
      (varyingFieldQuasiEtaleTopology Y) where
  cover_lift {U S} hS := by
    intro C g hC
    obtain ⟨n, V, p, hV, hpS, hp⟩ := hS ((quasiEtalePostcompose hf).map g) hC
    refine ⟨n, fun i => quasiEtaleLift hf (p i), fun i => quasiEtaleLiftHom hf (p i), hV,
      fun i => ?_, fun y => hp y⟩
    change S ((quasiEtalePostcompose hf).map (quasiEtaleLiftHom hf (p i) ≫ g))
    rw [Functor.map_comp, ← quasiEtaleLiftIso_hom_comp_assoc]
    exact S.downward_closed (hpS i) _

section Twisted

variable {G : Type z} [Group G] (ρX : G →* Aut X) (ρY : G →* Aut Y)
  (hρ : ∀ g : G, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom)

/-- Postcomposition with an equivariant arrow on the twisted categories: an arrow
covering the action of `g` on `X` covers the action of `g` on `Y`. -/
def twistedQuasiEtalePostcompose :
    TwistedOver varyingFieldQuasiEtale ρX ⥤ TwistedOver varyingFieldQuasiEtale ρY where
  obj U := ⟨(quasiEtalePostcompose hf).obj U.obj⟩
  map {U V} k :=
    let t : G := TwistedOver.Hom.twist (ρ := ρX) k
    let a : U.obj.left ⟶ V.obj.left := TwistedOver.Hom.left (ρ := ρX) k
    have w : a ≫ V.hom = U.hom ≫ (ρX t).asIso.hom := TwistedOver.Hom.w (ρ := ρX) k
    TwistedOver.homMk (ρ := ρY) t a (by
      change a ≫ V.hom ≫ f = (U.hom ≫ f) ≫ (ρY t).asIso.hom
      rw [← Category.assoc, w, Category.assoc, hρ, Category.assoc])
  map_id _ := TwistedOver.hom_ext rfl rfl
  map_comp _ _ := TwistedOver.hom_ext rfl rfl

/-- On ordinary arrows the twisted postcomposition is ordinary postcomposition. -/
theorem ι_comp_twistedQuasiEtalePostcompose :
    TwistedOver.ι varyingFieldQuasiEtale ρX ⋙ twistedQuasiEtalePostcompose hf ρX ρY hρ =
      quasiEtalePostcompose hf ⋙ TwistedOver.ι varyingFieldQuasiEtale ρY :=
  rfl

variable (A : Type*) [Category A]

/-- Pull back a sheaf on the twisted compact-probe site of `Y` to that of `X`. -/
def twistedQuasiEtaleSheafPullback :
    Sheaf (varyingFieldTwistedQuasiEtaleTopology ρY) A ⥤
      Sheaf (varyingFieldTwistedQuasiEtaleTopology ρX) A :=
  ObjectProperty.lift _
    (sheafToPresheaf _ A ⋙ (Functor.whiskeringLeft _ _ A).obj
      (twistedQuasiEtalePostcompose hf ρX ρY hρ).op)
    (fun F => (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldQuasiEtaleTopology X) _).2
      ((quasiEtalePostcompose hf).op_comp_isSheaf (varyingFieldQuasiEtaleTopology X)
        (varyingFieldQuasiEtaleTopology Y)
        ⟨_, (TwistedOver.isSheaf_iff_isSheaf_comp (varyingFieldQuasiEtaleTopology Y) F.obj).1
          F.property⟩))

/-- Forgetting the actions, the pullback is restriction along ordinary postcomposition. -/
def twistedQuasiEtaleSheafPullbackRestrictionIso :
    twistedQuasiEtaleSheafPullback hf ρX ρY hρ A ⋙
        TwistedOver.restriction ρX (varyingFieldQuasiEtaleTopology X) A ≅
      TwistedOver.restriction ρY (varyingFieldQuasiEtaleTopology Y) A ⋙
        (quasiEtalePostcompose hf).sheafPushforwardContinuous A
          (varyingFieldQuasiEtaleTopology X) (varyingFieldQuasiEtaleTopology Y) :=
  NatIso.ofComponents (fun _ => ObjectProperty.isoMk _ (Iso.refl _))
    (fun _ => Sheaf.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))

variable [TopologicalSpace G]

/-- A semilinear lift on a test arrow into `X` is a semilinear lift on its
composite with `f`, with the same subgroup and action. -/
def SemilinearActionLift.postcompose {W : SpaceOverField.{u, v}} {a : W ⟶ X}
    (l : SemilinearActionLift ρX a) : SemilinearActionLift ρY (a ≫ f) where
  subgroup := l.subgroup
  action := l.action
  continuousAction := l.continuousAction
  equivariant g := by
    rw [← Category.assoc, l.equivariant, Category.assoc, hρ, Category.assoc]

/-- Pullback along an equivariant postcomposition preserves discreteness for the
compact-probe lift systems: an admissible lift on a test object over `X` is an
admissible lift on its image, acting through the same underlying automorphisms. -/
theorem isDiscrete_twistedQuasiEtalePostcompose_op_comp {A : Type*} [Category A]
    {FA : A → A → Type*} {CA : A → Type*} [∀ M N, FunLike (FA M N) (CA M) (CA N)]
    [ConcreteCategory A FA] {F : (TwistedOver varyingFieldQuasiEtale ρY)ᵒᵖ ⥤ A}
    (hF : (semilinearCompactLiftSystem ρY).IsDiscrete F) :
    (semilinearCompactLiftSystem ρX).IsDiscrete
      ((twistedQuasiEtalePostcompose hf ρX ρY hρ).op ⋙ F) := by
  rintro U H a ⟨hU, l, hH, rfl⟩ s
  obtain ⟨K, hK, hs⟩ := hF ((twistedQuasiEtalePostcompose hf ρX ρY hρ).obj U) H
    ((SemilinearActionLift.postcompose ρX ρY hρ l).toTwistedAction.comp
      (Subgroup.inclusion hH)) ⟨hU, SemilinearActionLift.postcompose ρX ρY hρ l, hH, rfl⟩ s
  exact ⟨K, hK, fun h hh => hs h hh⟩

variable {FA : A → A → Type*} {CA : A → Type*} [∀ M N, FunLike (FA M N) (CA M) (CA N)]
  [ConcreteCategory A FA]

/-- Pull back smooth semilinear quasi-étale sheaves along an equivariant arrow
whose postcomposition preserves and reflects quasi-étale test arrows. -/
def semilinearQuasiEtaleGSheafPullback :
    SemilinearQuasiEtaleGSheaf ρY A ⥤ SemilinearQuasiEtaleGSheaf ρX A :=
  ((semilinearCompactLiftSystem ρX).discreteSheafProperty A
      (varyingFieldTwistedQuasiEtaleTopology ρX)).lift
    ((semilinearCompactLiftSystem ρY).discreteSheafInclusion A
        (varyingFieldTwistedQuasiEtaleTopology ρY) ⋙
      twistedQuasiEtaleSheafPullback hf ρX ρY hρ A)
    (fun F => isDiscrete_twistedQuasiEtalePostcompose_op_comp hf ρX ρY hρ F.property)

end Twisted

end Langlands.Analytic.SpaceOverField
