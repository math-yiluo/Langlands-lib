import Langlands.AbelianScheme.Tate.SemiabelianFiniteFieldAction

/-! # Finite field models for the Tate actions of a split semiabelian presentation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Padic

namespace Langlands.GroupScheme.Tate.PrimeAdic

variable {S T D : Scheme.{u}} {a : D ⟶ S} {G : Grp (Over S)} {X : Grp (Over D)}
  (e : X ≅ (Over.pullback a).mapGrp.obj G) (b : T ⟶ S) (c : D ⟶ T) (h : c ≫ b = a)

/-- Read the geometric group as the pullback of the model extended to `T`. -/
def extendModelIso (h : c ≫ b = a) :
    X ≅ (Over.pullback c).mapGrp.obj ((Over.pullback b).mapGrp.obj G) :=
  e ≪≫ (h ▸ baseChangeCompIso b c G : (Over.pullback a).mapGrp.obj G ≅ _)

theorem modelProjection_extendModelIso :
    modelProjection (extendModelIso e b c h) ≫ pullback.fst G.X.hom b = modelProjection e := by
  subst a
  let i := baseChangeCompIso b c G
  have hi : i.hom.hom.hom.left ≫ i.inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) i.hom_inv_id
  change ((e.hom.hom.hom.left ≫ i.hom.hom.hom.left) ≫ pullback.fst (pullback.snd G.X.hom b) c) ≫
    pullback.fst G.X.hom b = e.hom.hom.hom.left ≫ pullback.fst G.X.hom (c ≫ b)
  erw [Category.assoc, ← baseChangeCompIso_inv_fst, Category.assoc, ← Category.assoc i.hom.hom.hom.left,
    hi, Category.id_comp]

/-- Restricting the action to the larger base gives the action from the extended model. -/
theorem modelTateAction_extendModelIso [IsCommMonObj X.X] (h : c ≫ b = a) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Over.mk a ⟶ Over.mk a) (τ : Over.mk c ⟶ Over.mk c) (hστ : σ.left = τ.left) :
    modelTateAction (extendModelIso e b c h) ℓ τ = modelTateAction e ℓ σ := by
  unfold modelTateAction
  congr 1
  ext x : 1
  apply (modelPointsEquiv e).injective
  rw [modelPointAction_apply]
  apply Over.OverMorphism.ext
  let d := extendModelIso e b c h
  have hx := congrArg (fun f => f.left ≫ pullback.fst G.X.hom b) (modelPointAction_apply d τ x)
  simp only [modelPointsEquiv_left, Over.comp_left, d] at hx
  erw [Category.assoc, modelProjection_extendModelIso, Category.assoc, Category.assoc,
    modelProjection_extendModelIso] at hx
  rw [Over.comp_left, hστ, modelPointsEquiv_left, modelPointsEquiv_left]
  exact hx

end Langlands.GroupScheme.Tate.PrimeAdic

open Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme.SplitSemiabelianPresentation

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {J : CommGroupScheme (Spec (.of k))} (P : SplitSemiabelianPresentation J)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap F k))
local notation "o" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- After finite extension the quotient and split torus have models acting compatibly
with the original action on the middle group, over a further finite extension. -/
def HasFiniteFieldTateActions {H : Grp (Over (Spec (.of F)))}
    (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ M : IntermediateField F k, Finite M ∧
    ∃ (A : AbelianScheme (Spec (.of M)))
      (e : P.quotient ≅ (AbelianScheme.baseChange (Spec.algebraMap M k)).obj A)
      (L : IntermediateField M k), Finite L ∧
    ∀ (σ : Over.mk b ⟶ Over.mk b) (τ : Over.mk (Spec.algebraMap M k) ⟶ Over.mk (Spec.algebraMap M k)),
      σ.left = τ.left → τ.left ≫ Spec.algebraMap L k = Spec.algebraMap L k →
      (rationalMap o ℓ P.toricHom).comp (modelTateAction (P.toricModelIso M) ℓ τ) =
        (modelTateAction j ℓ σ).comp (rationalMap o ℓ P.toricHom) ∧
      (rationalMap o ℓ (CommGroupScheme.groupHom P.quotientMap)).comp (modelTateAction j ℓ σ) =
        (modelTateAction (P.quotientModelIso e) ℓ τ).comp
          (rationalMap o ℓ (CommGroupScheme.groupHom P.quotientMap))

theorem hasFiniteFieldTateActions [Finite F] [Algebra.IsAlgebraic F k]
    {H : Grp (Over (Spec (.of F)))} [Smooth H.X.hom] [QuasiCompact H.X.hom]
    [QuasiSeparated H.X.hom] (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H)
    (ℓ : ℕ) [Fact ℓ.Prime] : P.HasFiniteFieldTateActions j ℓ := by
  obtain ⟨M, hM, _, A, ⟨e⟩⟩ := exists_finiteFieldModel F P.quotient ∅
  have : Algebra.IsAlgebraic M k := Algebra.IsAlgebraic.tower_top (K := F) M
  let f := Spec.map (CommRingCat.ofHom (algebraMap F M))
  let g := Spec.map (CommRingCat.ofHom (algebraMap M k))
  have h : g ≫ f = b := by
    unfold f g
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F M k]
  let H' := (Over.pullback f).mapGrp.obj H
  have : Smooth H'.X.hom := inferInstanceAs (Smooth (pullback.snd H.X.hom f))
  have : QuasiCompact H'.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H.X.hom f))
  have : QuasiSeparated H'.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd H.X.hom f))
  obtain ⟨L, hL, hact⟩ := P.hasCompatibleTateActions (extendModelIso j f g h) e ℓ
  refine ⟨M, hM, A, e, L, hL, ?_⟩
  intro σ τ hστ hτ
  have ha := hact τ hτ
  rw [modelTateAction_extendModelIso j f g h ℓ σ τ hστ] at ha
  exact ha

end Langlands.AbelianScheme.SplitSemiabelianPresentation
