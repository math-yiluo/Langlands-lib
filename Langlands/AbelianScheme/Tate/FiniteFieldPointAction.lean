import Langlands.AlgebraicGeometry.FiniteFieldPointNaturality
import Langlands.AbelianScheme.NeronInertiaTateHomNaturality
import Langlands.AbelianScheme.KernelBaseChange

/-! # Finite fields of equivariance for geometric Tate maps -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Padic

namespace Langlands.GroupScheme.Tate.PrimeAdic

section

variable {S D : Scheme.{u}} {b : D ⟶ S}
  {G H : Grp (Over S)} {X Y : Grp (Over D)}
  (e : X ≅ (Over.pullback b).mapGrp.obj G) (d : Y ≅ (Over.pullback b).mapGrp.obj H)

/-- The projection to a model given by an isomorphism with its base change. -/
def modelProjection : X.X.left ⟶ G.X.left :=
  e.hom.hom.hom.left ≫ pullback.fst G.X.hom b

theorem modelProjection_isPullback : IsPullback (modelProjection e) X.X.hom G.X.hom b := by
  let j := (Over.forget D).mapIso ((Grp.forget (Over D)).mapIso e)
  have hj : j.hom ≫ pullback.snd G.X.hom b = X.X.hom := Over.w e.hom.hom.hom
  refine IsPullback.of_iso_pullback ⟨?_⟩ j rfl hj
  change (j.hom ≫ pullback.fst G.X.hom b) ≫ G.X.hom = X.X.hom ≫ b
  erw [Category.assoc, pullback.condition, ← Category.assoc, hj]
  rfl

/-- The sections of a geometric group identified with points of its model. -/
def modelPointsEquiv : (Over.mk (𝟙 D) ⟶ X.X) ≃* (Over.mk b ⟶ G.X) :=
  let i : Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 D)) :=
    Over.isoMk (Iso.refl _) (by simp)
  let j : ((Over.map b).obj (Over.mk (𝟙 D)) ⟶ G.X) ≃* (Over.mk b ⟶ G.X) :=
    { toFun := fun x => i.hom ≫ x
      invFun := fun x => i.inv ≫ x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => MonObj.comp_mul _ _ _ }
  ((MulEquiv.ofBijective _ (postcompPoints_bijective _ e)).trans
    (baseChangePointsEquiv b G (Over.mk (𝟙 D)))).trans j

theorem modelPointsEquiv_left (x : Over.mk (𝟙 D) ⟶ X.X) :
    (modelPointsEquiv e x).left = x.left ≫ modelProjection e := by
  change 𝟙 D ≫ ((x.left ≫ e.hom.hom.hom.left) ≫ pullback.fst G.X.hom b) = _
  erw [Category.id_comp, Category.assoc]

/-- The action on geometric sections read by precomposition on the model. -/
def modelPointAction (σ : Over.mk b ⟶ Over.mk b) :
    (Over.mk (𝟙 D) ⟶ X.X) →* (Over.mk (𝟙 D) ⟶ X.X) :=
  (modelPointsEquiv e).symm.toMonoidHom.comp
    ((precompPoints σ G).comp (modelPointsEquiv e).toMonoidHom)

theorem modelPointAction_apply (σ : Over.mk b ⟶ Over.mk b) (x : Over.mk (𝟙 D) ⟶ X.X) :
    modelPointsEquiv e (modelPointAction e σ x) = σ ≫ modelPointsEquiv e x :=
  (modelPointsEquiv e).apply_symm_apply _

variable [IsCommMonObj G.X] [IsCommMonObj H.X] [IsCommMonObj X.X] [IsCommMonObj Y.X]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Tate module identification induced by a model. -/
def modelTateEquiv : Rational X (Over.mk (𝟙 D)) ℓ ≃ₗ[ℚ_[ℓ]] Rational G (Over.mk b) ℓ :=
  rationalPointMapEquiv ℓ (φ := (modelPointsEquiv e).toMonoidHom)
    (modelPointsEquiv e).injective Nat.one_pos
    (fun y => (modelPointsEquiv e).surjective (y ^ (1 : ℕ)))

/-- The induced action on geometric Tate vectors. -/
def modelTateAction (σ : Over.mk b ⟶ Over.mk b) :
    Module.End ℚ_[ℓ] (Rational X (Over.mk (𝟙 D)) ℓ) :=
  rationalPointMap ℓ (modelPointAction e σ)

theorem modelTateEquiv_action (σ : Over.mk b ⟶ Over.mk b) (x : Rational X (Over.mk (𝟙 D)) ℓ) :
    modelTateEquiv e ℓ (modelTateAction e ℓ σ x) =
      rationalPointMap ℓ (precompPoints σ G) (modelTateEquiv e ℓ x) := by
  let a := (modelPointsEquiv e).toMonoidHom
  have he : a.comp (modelPointAction e σ) = (precompPoints σ G).comp a :=
    MonoidHom.ext (modelPointAction_apply e σ)
  change rationalPointMap ℓ a (rationalPointMap ℓ (modelPointAction e σ) x) =
    rationalPointMap ℓ (precompPoints σ G) (rationalPointMap ℓ a x)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (rationalPointMap ℓ (precompPoints σ G)),
    ← rationalPointMap_comp, ← rationalPointMap_comp, he]

omit [IsCommMonObj G.X] in
/-- Transporting precomposition along a model respects powers. -/
theorem modelTateAction_pow (σ : CategoryTheory.End (Over.mk b)) (n : ℕ) :
    modelTateAction e ℓ (σ ^ n).asHom = modelTateAction e ℓ σ.asHom ^ n := by
  induction n with
  | zero =>
    have he : modelPointAction e (σ ^ 0).asHom = postcompPoints _ (𝟙 X) := by
      ext x : 1
      apply (modelPointsEquiv e).injective
      rw [modelPointAction_apply]
      change 𝟙 _ ≫ modelPointsEquiv e x = modelPointsEquiv e (x ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]
    rw [modelTateAction, he, rationalPointMap_postcompPoints, rationalMap_id, pow_zero]
    rfl
  | succ n ih =>
    have he : modelPointAction e (σ ^ (n + 1)).asHom =
        (modelPointAction e (σ ^ n).asHom).comp (modelPointAction e σ.asHom) := by
      ext x : 1
      apply (modelPointsEquiv e).injective
      rw [MonoidHom.comp_apply, modelPointAction_apply, modelPointAction_apply,
        modelPointAction_apply, pow_succ']
      exact Category.assoc _ _ _
    rw [pow_succ (modelTateAction e ℓ σ.asHom), ← ih, modelTateAction, he, rationalPointMap_comp]
    rfl

end

section

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H J : Grp (Over (Spec (.of F)))} {X Y Z : Grp (Over (Spec (.of k)))}

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap F k))

variable (e : X ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F k)))).mapGrp.obj G)
  (d : Y ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F k)))).mapGrp.obj H)
  (j : Z ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F k)))).mapGrp.obj J)

private theorem modelPointAction_natural (f : X ⟶ Y) (σ : Over.mk b ⟶ Over.mk b)
    (h : PointNaturality (modelProjection e) (modelProjection d) X.X.hom f.hom.hom.left σ.left) :
    (postcompPoints _ f).comp (modelPointAction e σ) =
      (modelPointAction d σ).comp (postcompPoints _ f) := by
  ext x : 1
  apply (modelPointsEquiv d).injective
  simp only [MonoidHom.comp_apply, modelPointAction_apply]
  apply Over.OverMorphism.ext
  have hy : (modelPointAction e σ x).left ≫ modelProjection e = σ.left ≫ x.left ≫ modelProjection e := by
    rw [← modelPointsEquiv_left, ← modelPointsEquiv_left, modelPointAction_apply]
    rfl
  have he := h x.left (modelPointAction e σ x).left (Over.w x) (Over.w _) hy
  rw [modelPointsEquiv_left, Over.comp_left, modelPointsEquiv_left]
  simpa only [postcompPoints_apply, Over.comp_left, Category.assoc] using he

variable [IsCommMonObj X.X] [IsCommMonObj Y.X] [IsCommMonObj Z.X]
  (ℓ : ℕ) [Fact ℓ.Prime]

theorem modelTateAction_natural (f : X ⟶ Y) (σ : Over.mk b ⟶ Over.mk b)
    (h : PointNaturality (modelProjection e) (modelProjection d) X.X.hom f.hom.hom.left σ.left) :
    (rationalMap _ ℓ f).comp (modelTateAction e ℓ σ) =
      (modelTateAction d ℓ σ).comp (rationalMap _ ℓ f) := by
  rw [← rationalPointMap_postcompPoints, modelTateAction, modelTateAction,
    ← rationalPointMap_comp, ← rationalPointMap_comp, modelPointAction_natural e d f σ h]

/-- Two homomorphisms of geometric group schemes intertwine the Tate actions from their
models over a finite field after passage to a common finite extension. -/
theorem exists_finiteField_modelTateAction_pair [Finite F] [Algebra.IsAlgebraic F k]
    [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] [LocallyOfFinitePresentation H.X.hom]
    [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] [LocallyOfFinitePresentation J.X.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ L : IntermediateField F k, Finite L ∧
      ∀ σ : Over.mk b ⟶ Over.mk b, σ.left ≫ Spec.map (CommRingCat.ofHom (algebraMap L k)) =
        Spec.map (CommRingCat.ofHom (algebraMap L k)) →
        (rationalMap _ ℓ f).comp (modelTateAction e ℓ σ) =
          (modelTateAction d ℓ σ).comp (rationalMap _ ℓ f) ∧
        (rationalMap _ ℓ g).comp (modelTateAction d ℓ σ) =
          (modelTateAction j ℓ σ).comp (rationalMap _ ℓ g) := by
  obtain ⟨L, hL, h⟩ := exists_finiteField_pointNaturality_pair (modelProjection_isPullback e)
    (modelProjection_isPullback d) (modelProjection_isPullback j)
    f.hom.hom.left (Over.w f.hom.hom) g.hom.hom.left (Over.w g.hom.hom)
  exact ⟨L, hL, fun σ hσ => ⟨modelTateAction_natural e d ℓ f σ (h σ.left hσ).1,
    modelTateAction_natural d j ℓ g σ (h σ.left hσ).2⟩⟩

end

end Langlands.GroupScheme.Tate.PrimeAdic
