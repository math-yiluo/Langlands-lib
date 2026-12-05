import Langlands.Correspondence.Laumon.TraitEndExchangeTriangle
import Langlands.Correspondence.Laumon.TraitEndGaloisSquares
import Langlands.Tactic.ExactOpaque
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients

/-!
# The exchange along an automorphism of the end trait intertwines the actions

Let `g` be an endomorphism of a chart over `Spec ν` such that the induced endomorphism of the
strict chart is an isomorphism, let `h : StrictTraitGenericPointsWeaklyEtaleStatement` (the generic
points of the strict target trait are weakly étale, proved in the Library as
`strictTraitGenericPointsWeaklyEtale`), and let `S` be maps on the vanishing cycles whose maps `Φ(u)`
and actions are the transports of the functorial cones of specialization
`chartSpecializationCone Λ f h` (as for the system `chartConeSystem`). For an exchange of vanishing-cycles triangles along the model endomorphism
whose third component is the transport of the third component of `chartModelConeTriangleHom`,
`traitEndThird_comp_map_intertwining` proves that the composite of that third component with the
map `Φ(Lπ^* κ)` intertwines the actions of `σ` and `σ'` whenever `σ' ∘ νΩ = νΩ ∘ σ`; it is the
relation `chartModel_vanishing_intertwining` instantiated with the Galois squares of
`TraitEndGaloisSquares`. `isIso_map_of_isFunctorial` records that functorial
maps `Φ` preserve isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

set_option maxHeartbeats 400000 in
/-- **The third component of the exchange intertwines the actions.** Given the weak-étaleness
hypothesis `h : StrictTraitGenericPointsWeaklyEtaleStatement`, for an exchange `t` along the model
endomorphism whose third component is the transport of the third component of
`chartModelConeTriangleHom`, and maps `Φ(u)` and actions of `S` given by the transports of the
functorial cones of specialization `chartSpecializationCone Λ f h`, the composite `t₃ ≫ Φ(Lπ^* κ)` intertwines the action of `σ`
on `Φ(B)` with that of `σ'` on `Φ(B')` whenever `σ' ∘ νΩ = νΩ ∘ σ`. -/
theorem traitEndThird_comp_map_intertwining
    [@IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) f).total
      (traitNearbyModel (endStrictRingHom k) f).total (traitEndStrictChart ν νs hs f g hg)]
    (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (hmap : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (u : K ⟶ K'),
      S.map Λ u = (chartSpecializationCone Λ f h).transportMap
        (chartVanishingTriangle_distinguished Λ f) u)
    (hact : ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      S.act Λ B σ hσ = (chartSpecializationCone Λ f h).transportHom
        (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
        (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
        (chartActTriangle Λ f h B σ hσ).hom₃)
    (B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (κ : L((g)^*⟦Λ⟧).obj B ⟶ B') (t : TraitEndExchange ν νs τ hs hτ f g hg Λ B)
    (h₃ : t.hom₃ = (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((traitEndSpecial ν νs τ hs hτ f g hg)^*⟦Λ⟧)
          (chartModelConeTriangleHom (ι := endStrictRingHom k) Λ f
            (traitEndStrictChart ν νs hs f g hg) (traitEndSpecial ν νs τ hs hτ f g hg)
            (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)
            (traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg)
            (pullback.lift_fst _ _ _ : traitEndSpecial ν νs τ hs hτ f g hg ≫
              (traitNearbyModel (endStrictRingHom k) f).i =
                (traitNearbyModel (endStrictRingHom k) f).i ≫ traitEndStrictChart ν νs hs f g hg) h
            (strictChartPullback Λ (endStrictRingHom k) f B)
            (strictChartPullback Λ (endStrictRingHom k) f (L((g)^*⟦Λ⟧).obj B))
            (traitEndInputIso ν νs hs f g hg Λ B)).hom₃)
    {σ σ' : Gal(endGenericClosure k/endField k)}
    (hσσ' : σ'.toRingHom.comp νΩ = νΩ.comp σ.toRingHom) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : traitEndSpecial ν νs τ hs hτ f g hg ≫
          strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) =
        traitEndSpecial ν νs τ hs hτ f g hg ≫
          strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))).hom.app
          (vanishingCycles Λ (ι := endStrictRingHom k) f B) ≫
        L((traitEndSpecial ν νs τ hs hτ f g hg)^*⟦Λ⟧).map
          (S.act Λ B σ (strictRingGalois_comp_endStrictRingHom σ)) ≫
        (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
          S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ)) =
      (leftDerivedUpperStarCompOfEq Λ
          (traitEndSpecial_galois ν νs νK νΩ τ hs hK hΩ hτ hσσ' f g hg)).hom.app
          (vanishingCycles Λ (ι := endStrictRingHom k) f B) ≫
        L((strictChartSpecialGalois f σ' (strictRingGalois_comp_endStrictRingHom σ'))^*⟦Λ⟧).map
          (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
            S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ)) ≫
        S.act Λ B' σ' (strictRingGalois_comp_endStrictRingHom σ') := by
  have key := chartModel_vanishing_intertwining (ι := endStrictRingHom k) Λ f
    (traitEndStrictChart ν νs hs f g hg) (traitEndSpecial ν νs τ hs hτ f g hg)
    (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)
    (traitEndGeometricGeneric_comm ν νs νK νΩ hs hK hΩ f g hg)
    (pullback.lift_fst _ _ _ : traitEndSpecial ν νs τ hs hτ f g hg ≫
      (traitNearbyModel (endStrictRingHom k) f).i =
        (traitNearbyModel (endStrictRingHom k) f).i ≫ traitEndStrictChart ν νs hs f g hg) h
    σ σ' (strictRingGalois_comp_endStrictRingHom σ) (strictRingGalois_comp_endStrictRingHom σ')
    (traitEndStrictChart_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
    (traitEndSpecial_galois ν νs νK νΩ τ hs hK hΩ hτ hσσ' f g hg)
    (traitEndGeometricGeneric_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
    B (L((g)^*⟦Λ⟧).obj B) B' (traitEndInputIso ν νs hs f g hg Λ B) κ ?hc
    (S.act Λ B σ (strictRingGalois_comp_endStrictRingHom σ)) ?ha
    (S.act Λ B' σ' (strictRingGalois_comp_endStrictRingHom σ')) ?ha'
    (traitEndThird ν νs τ hs hτ f g hg Λ B t) ?h₃
    (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ)) ?hm
  case hc =>
    exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
      traitEndInputIso_galois ν νs hs f g hg Λ B
        (traitEndStrictChart_galois ν νs νK νΩ hs hK hΩ hσσ' f g hg)
  case ha =>
    exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
      hact B σ (strictRingGalois_comp_endStrictRingHom σ)
  case ha' =>
    exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
      hact B' σ' (strictRingGalois_comp_endStrictRingHom σ')
  case h₃ =>
    exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h₃
  case hm =>
    exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq]
      hmap (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ)
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] key

end Langlands.Henniart.Laumon
