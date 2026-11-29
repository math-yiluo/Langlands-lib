import Langlands.Correspondence.Laumon.DeckBaseChange
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierChartAction
import WeilConjectures.AlgebraicGeometry.GeometricFrobenius

/-!
# The translations of the Artin–Schreier covering and base change to `k̄`

Let `k` be a finite field with `q` elements and `AS_q : 𝔸¹_k ⟶ 𝔸¹_k`, `x ↦ x ^ q - x`, the
Artin–Schreier map, a Galois covering with group `k` acting by the translations `σ_c : x ↦ x + c`
(Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Exemple (1.1.3), pp. 138–139, for `J = 𝔾_a`). The translation action of `k` on the condensed
pushforward `AS_* Λ` (`AlgebraicGeometry.ProEtale.condensedArtinSchreierTranslationAction`) is the
deck action of the covering. This module proves that its base change along the projection
`p : 𝔸¹_{k̄} ⟶ 𝔸¹_k` is the regular deck endomorphism of `ĀS_* Λ` defined by the geometric
translation `σ̄_c`, through the base change morphism `p^* AS_* ⟶ ĀS_* p^*` and the unit
comparison of `p^*`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

/-- The Artin–Schreier map `AS_q` of `𝔸¹_k` lies over `Spec k`. -/
instance artinSchreierMap_isOver :
    (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)).IsOver (Spec (.of k)) :=
  ⟨AffineSpace.artinSchreierMap_over PUnit (Spec (.of k)) (Fintype.card k)⟩

omit [Fintype k] in
/-- The translation `σ_c` of `𝔸¹_k` lies over `Spec k`. -/
theorem artinSchreierTranslation_over (c : k) :
    Etale.artinSchreierTranslation k c ≫ AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k) =
      AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k) :=
  AffineSpace.translation_over _

omit [Fintype k] in
/-- The base change `σ̄_c` of the translation `σ_c` to the algebraic closure. -/
abbrev geometricArtinSchreierTranslation (c : k) :
    (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber ⟶
      (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber :=
  Scheme.Hom.geometricFiberMap (Etale.artinSchreierTranslation k c)
    (artinSchreierTranslation_over k c)

/-- The base change `ĀS` of the Artin–Schreier map `AS_q` to the algebraic closure. -/
abbrev geometricArtinSchreierMapOfCard :
    (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber ⟶
      (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber :=
  Scheme.Hom.geometricFiberMap
    (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
    (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))

/-- `σ̄_c ≫ ĀS = ĀS`. -/
theorem geometricArtinSchreierTranslation_comp (c : k) :
    geometricArtinSchreierTranslation k c ≫ geometricArtinSchreierMapOfCard k =
      geometricArtinSchreierMapOfCard k :=
  Scheme.Hom.geometricFiber_hom_ext _
    (by rw [Category.assoc, Scheme.Hom.geometricFiberMap_comp_geometricFiberProj,
      Scheme.Hom.geometricFiberMap_comp_geometricFiberProj_assoc,
      Etale.artinSchreierTranslation_comp_artinSchreierMap])
    (by simp)

omit [Fintype k] in
/-- `σ̄_c` lies over `σ_c`. -/
theorem geometricArtinSchreierTranslation_comp_geometricFiberProj (c : k) :
    geometricArtinSchreierTranslation k c ≫
        (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj =
      (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj ≫
        Etale.artinSchreierTranslation k c :=
  Scheme.Hom.geometricFiberMap_comp_geometricFiberProj _ _

/-- The adjoint of the condensed translation action: `AS^* τ_c ≫ ε_AS` is the restriction of the
pushforward to the sheet `σ_c`, followed by the unit comparison of `σ_c^*`. -/
theorem upperStar_map_condensedArtinSchreierTranslationAction_comp_counit (c : k) :
    (CondensedRing.upperStar Λ
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).map
        (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ
        (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).counit.app
        (Mod.regular (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k))))) =
    CondensedRing.stalkLowerStarProj Λ
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c)
        (Mod.regular (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k))))) ≫
      (Functor.Monoidal.εIso (CondensedRing.upperStar Λ
        (Etale.artinSchreierTranslation k c))).inv := by
  have h1 := condensedArtinSchreierChart_translation Λ k 0 c
  rw [condensedArtinSchreierChart_zero, zero_add] at h1
  rw [h1]
  rfl

/-- **The condensed translation action commutes with base change to the algebraic closure.**
Pulling the translation `τ_c` of `AS_* Λ` back along `p : 𝔸¹_{k̄} ⟶ 𝔸¹_k` corresponds, under the
base change isomorphism `p^* AS_* ≅ ĀS_* p^*` and the unit comparison of `p^*`, to the regular
deck endomorphism of `ĀS_* Λ` defined by the geometric translation `σ̄_c`. -/
theorem condensedArtinSchreierTranslationAction_baseChange (c : k) :
    (CondensedRing.upperStar Λ
        (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).map
        (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
      (CondensedRing.lowerStarBaseChange Λ
        (Scheme.Hom.isPullback_geometricFiberMap
          (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
            (Spec (.of k)))).flip.toCommSq).app
        (Mod.regular (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k))))) ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map
        (Functor.Monoidal.εIso (CondensedRing.upperStar Λ
          (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj)).inv =
    (CondensedRing.lowerStarBaseChange Λ
        (Scheme.Hom.isPullback_geometricFiberMap
          (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
            (Spec (.of k)))).flip.toCommSq).app
        (Mod.regular (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k))))) ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map
        (Functor.Monoidal.εIso (CondensedRing.upperStar Λ
          (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj)).inv ≫
      (CondensedRing.regularDeckEnd Λ (geometricArtinSchreierMapOfCard k)
        (geometricArtinSchreierTranslation k c)
        (geometricArtinSchreierTranslation_comp k c)).asHom :=
  CondensedRing.deckEnd_lowerStarBaseChange
    (Scheme.Hom.isPullback_geometricFiberMap
      (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
      (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq
    (Etale.artinSchreierTranslation k c) (Etale.artinSchreierTranslation_comp_artinSchreierMap k c)
    (geometricArtinSchreierTranslation k c) (geometricArtinSchreierTranslation_comp k c)
    (geometricArtinSchreierTranslation_comp_geometricFiberProj k c)
    (condensedArtinSchreierTranslationAction Λ k c).asHom
    (upperStar_map_condensedArtinSchreierTranslationAction_comp_counit Λ k c)

/-- `condensedArtinSchreierTranslationAction_baseChange` with every module, unit comparison and
endomorphism occurring in it replaced by a variable constrained by an equation, so that it applies
to any presentation of these terms. -/
theorem condensedArtinSchreierTranslationAction_baseChange_of_eq (c : k)
    (R : Mod (Sheaf (Scheme.ProEt.topology (AffineSpace PUnit (Spec (.of k)))) Ab.{u + 1}) (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k)))))
    (hR : R = Mod.regular (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k)))))
    (U : Mod (Sheaf (Scheme.ProEt.topology ((AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber)) Ab.{u + 1}) (condensedRingObj Λ ((AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber)))
    (hU : U = Mod.regular (condensedRingObj Λ ((AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber)))
    (ε : U ≅ (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).obj R)
    (hε : HEq ε (Functor.Monoidal.εIso (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj)))
    (t : (CondensedRing.lowerStar Λ (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj R ⟶ (CondensedRing.lowerStar Λ (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj R)
    (ht : HEq t (condensedArtinSchreierTranslationAction Λ k c).asHom)
    (d : (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).obj U ⟶
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).obj U)
    (hd : HEq d (CondensedRing.regularDeckEnd Λ (geometricArtinSchreierMapOfCard k)
        (geometricArtinSchreierTranslation k c)
        (geometricArtinSchreierTranslation_comp k c)).asHom) :
    (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).map t ≫
      (CondensedRing.lowerStarBaseChange Λ (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app R ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map ε.inv =
    (CondensedRing.lowerStarBaseChange Λ (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app R ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map ε.inv ≫ d := by
  subst hR hU
  obtain rfl := eq_of_heq hε
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hd
  exact condensedArtinSchreierTranslationAction_baseChange Λ k c

omit [Fintype k] in
/-- The regular module of the coefficient ring on `𝔸¹_k`. -/
def artinSchreierRegular :
    Mod (Sheaf (Scheme.ProEt.topology (AffineSpace PUnit (Spec (.of k)))) Ab.{u + 1}) (condensedRingObj Λ (AffineSpace PUnit (Spec (.of k)))) :=
  Mod.regular _

omit [Fintype k] in
/-- The regular module of the coefficient ring on `𝔸¹_{k̄}`. -/
def geometricArtinSchreierRegular :
    Mod (Sheaf (Scheme.ProEt.topology ((AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber)) Ab.{u + 1}) (condensedRingObj Λ ((AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiber)) :=
  Mod.regular _

omit [Fintype k] in
/-- The unit comparison `Λ ≅ p^* Λ` of the pullback along `p : 𝔸¹_{k̄} ⟶ 𝔸¹_k`. -/
def artinSchreierUnitIso :
    geometricArtinSchreierRegular Λ k ≅
      (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).obj (artinSchreierRegular Λ k) :=
  Functor.Monoidal.εIso (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj)

/-- `condensedArtinSchreierTranslationAction_baseChange` stated with the named regular modules and
unit comparison. -/
theorem condensedArtinSchreierTranslationAction_baseChange_named (c : k) :
    (CondensedRing.upperStar Λ (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).map
        (X := (CondensedRing.lowerStar Λ (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular Λ k))
        (Y := (CondensedRing.lowerStar Λ (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular Λ k))
        (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
      (CondensedRing.lowerStarBaseChange Λ (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular Λ k) ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map
        (artinSchreierUnitIso Λ k).inv =
    (CondensedRing.lowerStarBaseChange Λ (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))
          (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular Λ k) ≫
      (CondensedRing.lowerStar Λ (geometricArtinSchreierMapOfCard k)).map
        (artinSchreierUnitIso Λ k).inv ≫
      (CondensedRing.regularDeckEnd Λ (geometricArtinSchreierMapOfCard k)
        (geometricArtinSchreierTranslation k c)
        (geometricArtinSchreierTranslation_comp k c)).asHom :=
  condensedArtinSchreierTranslationAction_baseChange_of_eq Λ k c (artinSchreierRegular Λ k) rfl
    (geometricArtinSchreierRegular Λ k) rfl (artinSchreierUnitIso Λ k) HEq.rfl
    (condensedArtinSchreierTranslationAction Λ k c).asHom HEq.rfl
    (CondensedRing.regularDeckEnd Λ (geometricArtinSchreierMapOfCard k)
        (geometricArtinSchreierTranslation k c)
        (geometricArtinSchreierTranslation_comp k c)).asHom HEq.rfl

omit [IsCommMonObj Λ] in
/-- The condensed Artin–Schreier pushforward, with the named regular module. -/
theorem condensedArtinSchreierPushforward_eq :
    condensedArtinSchreierPushforward Λ k =
      (CondensedRing.lowerStar Λ (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular Λ k) := rfl

end AlgebraicGeometry.ProEtale
