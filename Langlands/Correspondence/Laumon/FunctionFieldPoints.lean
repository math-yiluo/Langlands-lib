import Langlands.Correspondence.Laumon.EndPointCharts
import WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback

/-!
# Points of integral schemes from embeddings of their function fields

A ring map `α : κ(X) → Ω` gives the point `Spec α ≫ X.fromSpecStalk η : Spec Ω → X` at the generic
point. This module records how such points factor through local rings and compose with morphisms
(`specMap_comp_fromSpecStalk_genericPoint`, `specMap_comp_fromSpecStalk_genericPoint_comp`), what
their ring maps on global sections are (`pointRingHom_specMap_comp_fromSpecStalk`), and that for a
`κ(ℙ¹)`-algebra structure on `Ω̄` compatible with `endStalkHom κ e` the point is the geometric point
`gmEndPoint κ e` of `𝔾_m ⊆ ℙ¹` (`specMap_algebraMap_comp_fromSpecStalk_eq_gmEndPoint`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {Ω : Type u} [Field Ω]

/-- The point `Spec Ω → X` of a ring map `κ(X) → Ω` factors through the local ring at any point
`x`, by the restriction of the ring map to `𝒪_{X,x}`. -/
theorem specMap_comp_fromSpecStalk_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (α : X.functionField →+* Ω) (x : X) :
    Spec.map (CommRingCat.ofHom α) ≫ X.fromSpecStalk (genericPoint X) =
      Spec.map (CommRingCat.ofHom (α.comp (algebraMap (X.presheaf.stalk x) X.functionField))) ≫
        X.fromSpecStalk x := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  congr 1
  exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes trivial)).symm

/-- The point of a ring map `κ(Y) → Ω`, followed by `f : Y ⟶ X` mapping generic point to generic
point, is the point of its composite with the map of function fields. -/
theorem specMap_comp_fromSpecStalk_genericPoint_comp {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) (hgen : f (genericPoint Y) = genericPoint X)
    (τ : Y.functionField →+* Ω) :
    Spec.map (CommRingCat.ofHom τ) ≫ Y.fromSpecStalk (genericPoint Y) ≫ f =
      Spec.map (CommRingCat.ofHom (τ.comp (f.functionFieldMap hgen).hom)) ≫
        X.fromSpecStalk (genericPoint X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.functionFieldMap, CommRingCat.hom_comp,
    ← RingHom.comp_assoc]
  simp only [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

variable (κ : Type u) [Field κ]

/-- **The geometric point at an end through the function field of `ℙ¹`.** For a `κ(ℙ¹)`-algebra
structure on `Ω̄ = AlgebraicClosure (endGenericClosure κ)` extending
`𝒪_{ℙ¹,e} → endRing κ → endField κ → Ω̄`, the corresponding point `Spec Ω̄ → ℙ¹` is the geometric
point `gmEndPoint κ e` of `𝔾_m ⊆ ℙ¹`, at the ends `0` and `∞`. -/
theorem specMap_algebraMap_comp_fromSpecStalk_eq_gmEndPoint (e : FourierEnd)
    (he : e = .zero ∨ e = .infinity)
    [Algebra (ProjectiveLine (Spec (.of κ))).functionField (AlgebraicClosure (endGenericClosure κ))]
    (hcompat : ∀ a, algebraMap _ (AlgebraicClosure (endGenericClosure κ))
      (algebraMap _ (ProjectiveLine (Spec (.of κ))).functionField a) =
        algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))
          (algebraMap (endRing κ) (endField κ) (endStalkHom κ e a))) :
    Spec.map (CommRingCat.ofHom (algebraMap (ProjectiveLine (Spec (.of κ))).functionField
        (AlgebraicClosure (endGenericClosure κ)))) ≫
      (ProjectiveLine (Spec (.of κ))).fromSpecStalk (genericPoint _) =
      gmEndPoint κ e ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ)) := by
  rw [specMap_comp_fromSpecStalk_genericPoint _ (endProjectivePoint κ e)]
  have h : (algebraMap (ProjectiveLine (Spec (.of κ))).functionField
      (AlgebraicClosure (endGenericClosure κ))).comp (algebraMap _ _) =
      (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).comp
        ((algebraMap (endRing κ) (endField κ)).comp (endStalkHom κ e)) :=
    RingHom.ext hcompat
  rw [h]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [CommRingCat.ofHom_hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  change Spec.map (CommRingCat.ofHom (algebraMap (endField κ) _)) ≫ puncturedEndToTrait κ e ≫
    endTraitToProjectiveLine κ e = _
  rcases he with rfl | rfl
  · rw [puncturedEndToTrait_comp_endTraitToProjectiveLine_zero]
    rw [Category.id_comp]
  · rw [puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity]
    rw [Category.id_comp]

/-- The ring map of the point `Spec Ω → P` of a ring map `α : 𝒪_{P,p} → Ω` is `α` on germs. -/
theorem pointRingHom_specMap_comp_fromSpecStalk {P : Scheme.{u}} (p : P)
    (α : P.presheaf.stalk p →+* Ω) (c : Γ(P, ⊤)) :
    (Scheme.pointRingHom (Spec.map (CommRingCat.ofHom α) ≫ P.fromSpecStalk p)).hom c =
      α (P.presheaf.germ ⊤ p trivial c) := by
  have h : Spec.map (CommRingCat.ofHom α) ≫ P.fromSpecStalk p ≫ P.toSpecΓ =
      Spec.map (P.presheaf.germ ⊤ p trivial ≫ CommRingCat.ofHom α) := by
    rw [Scheme.fromSpecStalk_toSpecΓ]
    exact (Spec.map_comp _ _).symm
  change (Spec.preimage ((Spec.map (CommRingCat.ofHom α) ≫ P.fromSpecStalk p) ≫
    P.toSpecΓ)).hom c = _
  rw [Category.assoc, h, Spec.preimage_map]
  rfl

end Langlands.Henniart.Laumon
