import Langlands.Geometry.Building.Admissible.CentralTranslateStatement

/-!
# Central translates of admissible maps are admissible (KP Definition 14.0.1)

This module proves `Langlands.Geometry.Building.AdmissibleCentralTranslateStatement`: if
`Φ : B̃(G) → B̃(H)` is `f`-admissible, then so is `z ↦ Φ(z) + w` for every `w ∈ V(A_H)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- On a translated enlarged apartment `g · Ã(S)`, the central translate by `w` is translation of
the chart coordinate by `(0, w)`: it keeps the reduced coordinate and adds `w` to the central
one. -/
theorem centralTranslate_enlargedTranslatedApartmentMap (B : ValuationBuildingData G)
    (w : CentralFactor G) (g : rationalPoints G) (x : B.EnlargedApartment) :
    B.centralTranslate w (B.enlargedTranslatedApartmentMap g x) =
      B.enlargedTranslatedApartmentMap g (x.1, x.2 + w) := by
  unfold enlargedTranslatedApartmentMap
  rw [centralTranslate_smul]
  rfl

/-- A central translate `z ↦ Φ(z) + w` of an `f`-admissible map `Φ` of enlarged buildings is
`f`-admissible, with the same charts and torus maps and the chart map shifted by `(0, w)`. -/
theorem IsAdmissibleEnlargedMap.centralTranslate {B : ValuationBuildingData G}
    {B' : ValuationBuildingData H} {f : G ⟶ H} {Φ : B.EnlargedBuilding → B'.EnlargedBuilding}
    (hΦ : IsAdmissibleEnlargedMap B B' f Φ) (w : CentralFactor H) :
    IsAdmissibleEnlargedMap B B' f (B'.centralTranslate w ∘ Φ) where
  map_smul g y := by
    simp only [Function.comp_apply, hΦ.map_smul, centralTranslate_smul]
  apartment g := by
    obtain ⟨h, φ, hφ, a, ha, hav⟩ := hΦ.apartment g
    refine ⟨h, φ, hφ, fun x => ((a x).1, (a x).2 + w), fun x => ?_, fun v x => ?_⟩
    · simp only [Function.comp_apply, ha, centralTranslate_enlargedTranslatedApartmentMap]
    · simp only [hav]
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_vadd, vadd_eq_add, add_assoc]

end ValuationBuildingData

/-- `Langlands.Geometry.Building.AdmissibleCentralTranslateStatement`: translates by `V(A_H)` of
`f`-admissible maps of enlarged buildings are `f`-admissible. -/
theorem admissibleCentralTranslate : AdmissibleCentralTranslateStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hΦ w => hΦ.centralTranslate w

end Langlands.Geometry.Building
