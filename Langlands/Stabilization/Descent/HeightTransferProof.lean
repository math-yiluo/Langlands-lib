import Langlands.Stabilization.Descent.HeightTransfer
import Langlands.Stabilization.Descent.SupportHeightProof

/-! # Transfer of the affine height by comparison on the pinned torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global Global.AdelicGroupPoints GroupScheme Endoscopy.SimultaneousTransfer SupportHeight

universe u

namespace HeightTransfer

variable (F : Type u) [Field F] [NumberField F]
  (G H : GroupScheme (Spec (CommRingCat.of F)))

section Geometric

variable (E : Type u) [Field E] [Algebra F E]

omit [NumberField F] in
lemma project_left (x : rationalPoints ((extend F E).obj G)) :
    (project F G E x).left = x.left ≫ Limits.pullback.fst G.X.hom (Spec.algebraMap F E) :=
  baseChangeBasePointsEquiv_left (Spec.algebraMap F E) G x

set_option backward.isDefEq.respectTransparency false in
omit [NumberField F] in
lemma project_map (f : G ⟶ H) (x : rationalPoints ((extend F E).obj G)) :
    project F H E (rationalPoints.map ((extend F E).map f) x) =
      G.affinePointsTarget f (CommAlgCat.of F E) (project F G E x) := by
  apply Over.OverMorphism.ext
  simp only [project_left, affinePointsTarget_apply, Over.comp_left]
  change (x.left ≫ ((Over.pullback (Spec.algebraMap F E)).map f.hom.hom).left) ≫
    Limits.pullback.fst H.X.hom (Spec.algebraMap F E) =
    (x.left ≫ Limits.pullback.fst G.X.hom (Spec.algebraMap F E)) ≫ f.hom.hom.left
  simp only [Over.pullback_map_left, Category.assoc, Limits.pullback.lift_fst]

omit [NumberField F] in
lemma evaluate_conj (θ : G ≅ G) (χ : rationalCharacters G) (hχ : characterRestrict θ.hom χ = χ)
    (g x : rationalPoints ((extend F E).obj G)) :
    evaluate F G E χ ((rationalTwist ((extend F E).mapIso θ)).conj g x) =
      evaluate F G E χ x := by
  have ht : evaluate F G E χ (rationalPoints.map ((extend F E).map θ.hom) g) =
      evaluate F G E χ g := by
    change characterUnits F G χ.toMul _ (project F G E _) =
      characterUnits F G χ.toMul _ (project F G E g)
    rw [project_map, ← characterUnits_comp]
    change characterUnits F G (characterRestrict θ.hom χ).toMul _ _ = _
    rw [hχ]
  change evaluate F G E χ (g⁻¹ * x * rationalPoints.map ((extend F E).map θ.hom) g) = _
  rw [map_mul, map_mul, map_inv, ht, mul_comm _ (evaluate F G E χ g),
    mul_inv_cancel_left]

lemma evaluate_lift (χ : rationalCharacters G) (v : Place F)
    (j : placeCompletion F v ⟶ CommAlgCat.of F E) (x : PlaceGroupPoints F G v) :
    evaluate F G E χ (liftPoint F G E v j x) =
      extendUnit F E v j (characterUnits F G χ.toMul (placeCompletion F v) x) := by
  change characterUnits F G χ.toMul _ (project F G E ((project F G E).symm _)) = _
  rw [MulEquiv.apply_symm_apply]
  exact characterUnits_naturality F G χ.toMul j x

end Geometric

lemma matches_units [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (θ : G ≅ G) (β : H ≅ H)
    (χ : rationalCharacters G) (ψ : rationalCharacters H)
    (hχ : characterRestrict θ.hom χ = χ) (hψ : characterRestrict β.hom ψ = ψ)
    (c : RationalGroupPoints F (Line F)) (v : Place F)
    (x : PlaceGroupPoints F G v) (y : PlaceGroupPoints F H v)
    (hm : Matches F G H θ β χ ψ c v x y) :
    characterUnits F G χ.toMul (placeCompletion F v) x =
      characterUnits F H ψ.toMul (placeCompletion F v) y *
        characterUnits F (Line F) (taut F).toMul (placeCompletion F v)
          (atPlace F (Line F) v (rational F (Line F) c)) := by
  obtain ⟨E, _, _, _, j, hj, N, htor, he, t, g, h, hx, hy⟩ := hm
  have hi : Function.Injective (extendUnit F E v j) := Units.map_injective hj
  apply hi
  rw [map_mul, ← evaluate_lift, ← evaluate_lift, ← hx, ← hy, evaluate_conj F G E θ χ hχ,
    evaluate_conj F H E β ψ hψ, map_mul, map_mul, htor, he, mul_assoc]

local instance lineAffine : IsAffine (Line F).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback
    (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := ULift.{u} ℤ))))
    (Gm.toSpecZ (Spec (CommRingCat.of F))))
  infer_instance

section Logarithms

lemma eval_map (χ : rationalCharacters G) (g : AdelicGroupPoints F G) :
    characterLog F (Line F) (AdelicGroupPoints.map F G (Line F) χ.toMul g) (taut F) =
      characterLog F G g χ := by
  rw [characterLog_map]
  change characterLog F G g (Additive.ofMul (χ.toMul ≫ 𝟙 (Line F))) = _
  rw [Category.comp_id]
  rfl

variable [IsAffine G.X.left] [IsAffine H.X.left]

lemma log_difference (χ : rationalCharacters G) (ψ : rationalCharacters H)
    (v : Place F) (x : PlaceGroupPoints F G v) (y : PlaceGroupPoints F H v)
    (z : PlaceGroupPoints F (Line F) v)
    (he : characterUnits F G χ.toMul (placeCompletion F v) x =
      characterUnits F H ψ.toMul (placeCompletion F v) y *
        characterUnits F (Line F) (taut F).toMul (placeCompletion F v) z) :
    localLog F (Line F) (taut F) v z = localLog F G χ v x - localLog F H ψ v y := by
  have heq : AdelicGroupPoints.map F G (Line F) χ.toMul (ofPlace F G v x) =
      AdelicGroupPoints.map F H (Line F) ψ.toMul (ofPlace F H v y) *
        AdelicGroupPoints.map F (Line F) (Line F) (taut F).toMul (ofPlace F (Line F) v z) := by
    apply ext_atPlace F (Line F)
    intro w
    rw [map_mul, atPlace_map, atPlace_map, atPlace_map]
    by_cases h : w = v
    · subst w
      rw [atPlace_ofPlace_same, atPlace_ofPlace_same, atPlace_ofPlace_same]
      apply (Gm.affineUnitsEquiv (CommRingCat.of F) (placeCompletion F v)).injective
      rw [map_mul]
      exact he
    · rw [atPlace_ofPlace_of_ne F G v w h, atPlace_ofPlace_of_ne F H v w h,
        atPlace_ofPlace_of_ne F (Line F) v w h, map_one, map_one, map_one, one_mul]
  have ht := congrArg (fun a => characterLog F (Line F) a (taut F)) heq
  change characterLog F (Line F) _ (taut F) = characterLog F (Line F) _ (taut F) at ht
  rw [eval_map, characterLog_mul] at ht
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  unfold localLog
  rw [← eval_map F H ψ, ← eval_map F (Line F) (taut F)]
  exact ht.symm

end Logarithms

end HeightTransfer

open HeightTransfer

theorem heightTransfer : HeightTransferStatement.{u} := by
  intro F _ _ G H _ _ _ _ θ β χ ψ hχ hψ V K L ξ x ζ y hK hL hξ hζ c hin hout
  let := lineAffine F
  have hx := completed_finite F G χ V K ξ hK hξ x
  have hy := completed_finite F H ψ V L ζ hL hζ y
  have he : ∀ v, localLog F (Line F) (taut F) v
      (atPlace F (Line F) v (rational F (Line F) c)) =
        completed F G χ V ξ x v - completed F H ψ V ζ y v := by
    intro v
    unfold completed
    apply log_difference
    apply matches_units F G H θ β χ ψ hχ hψ
    split
    · exact hin v ‹_›
    · exact hout v ‹_›
  have hz := (characterLog_eq_zero_iff F (Line F) (rational F (Line F) c)).mpr
    (rationalNormOne F (Line F) c).property
  apply sub_eq_zero.mp
  unfold height
  rw [← finsum_sub_distrib hx hy]
  refine (eval_completed F (Line F) (taut F) (rational F (Line F) c)
    _ (hx.sub hy) he).trans ?_
  rw [hz]
  rfl

end Langlands.Stabilization.Descent
