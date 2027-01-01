import Langlands.Geometry.Perverse.AffineIntermediateWeights
import Langlands.Geometry.Perverse.AffineOpenHeartProof
import Langlands.Geometry.Perverse.WeightSubquotientsProof
import Langlands.Geometry.Perverse.ArithmeticDirectBoundsProof
import Langlands.Geometry.Perverse.OpenRestrictionProof

/-! # The quotient and subobject bounds for the image defining intermediate extension -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

private lemma adjointComparisons (ℓ : ℕ) [Fact ℓ.Prime] {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j) (e : OpenExtensionStable ℓ j)
    (r : PushStable ℓ j) (hp : ∀ K : Heart ℓ U, heart ℓ X ((push ℓ j r).obj K.obj) ∧
      heart ℓ X ((extendByZero ℓ j e).obj K.obj))
    (L R : Heart ℓ U ⥤ Heart ℓ X) (a : L ⊣ restrictHeart ℓ j h) (b : restrictHeart ℓ j h ⊣ R)
    (K : Heart ℓ U) :
    Nonempty ((extendByZero ℓ j e).obj K.obj ≅ (L.obj K).obj) ∧
    Nonempty ((push ℓ j r).obj K.obj ≅ (R.obj K).obj) := by
  let i := heart ℓ U
  let t := heart ℓ X
  let F := t.lift (i.ι ⋙ extendByZero ℓ j e) (fun A ↦ (hp A).2)
  let G := t.lift (i.ι ⋙ push ℓ j r) (fun A ↦ (hp A).1)
  let l : F ⊣ restrictHeart ℓ j h := Adjunction.restrictFullyFaithful (extendPull ℓ j e)
    i.fullyFaithfulι t.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  let m : restrictHeart ℓ j h ⊣ G := Adjunction.restrictFullyFaithful (pullPush ℓ j r)
    t.fullyFaithfulι i.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  exact ⟨⟨t.ι.mapIso ((l.leftAdjointUniq a).app K)⟩, ⟨t.ι.mapIso ((m.rightAdjointUniq b).app K)⟩⟩

theorem affineIntermediateWeights_of_heart_subquotients (ha : AffineOpenHeartStatement.{u})
    (hs : WeightSubquotientsStatement.{u}) : AffineIntermediateWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ ι w X U _ _ _ _ _ _ j _ _ h I hI K
  obtain ⟨L, R, a, b, π, m, _, _, fac⟩ := hI.2
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have := isNoetherian_of_locallyOfFiniteType X.hom
  let r : PushStable ℓ j.left := boundedConstructible_rightDerivedLowerStar_obj ℓ j
  let e := openExtensionStable ℓ j.left
  obtain ⟨⟨d⟩, ⟨c⟩⟩ := adjointComparisons ℓ j.left h e r (ha k ℓ X U j r e) L R a b K
  have hm := (arithmeticDirectBounds k ℓ ι w U X j).2
  have he := (arithmeticExtensions k ℓ X).2 ι w
  have u : ArithmeticWeightLE ι w U K.obj → ArithmeticWeightLE ι w X (I.obj K).obj := by
    intro hu
    apply ((hs k ℓ ι w X _ _ (π.app K)).2 (fac K).1).1
    have := he.1.2.1
    exact ObjectProperty.prop_of_iso (ArithmeticWeightLE ι w X)
      (((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j).app K.obj) ≪≫ d)
      (hm.1 K.obj hu)
  have v : ArithmeticWeightGE ι w U K.obj → ArithmeticWeightGE ι w X (I.obj K).obj := by
    intro hv
    apply ((hs k ℓ ι w X _ _ (m.app K)).1 (fac K).2.1).2
    have := he.2.1.2.1
    exact ObjectProperty.prop_of_iso (ArithmeticWeightGE ι w X) c (hm.2 r K.obj hv)
  exact ⟨u, v, fun hK ↦ ⟨u hK.1, v hK.2⟩⟩

theorem affineIntermediateWeights : AffineIntermediateWeightsStatement.{u} :=
  affineIntermediateWeights_of_heart_subquotients affineOpenHeart weightSubquotients

end Langlands.Geometry.Perverse
