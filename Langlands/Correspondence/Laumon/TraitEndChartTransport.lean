import Langlands.Correspondence.Laumon.SpecialStalkIntertwining
import Langlands.Correspondence.Laumon.TraitEndStalkTransport

/-!
# Transport of vanishing-cycles stalks along an automorphism of the end trait

Let `g` be an endomorphism of a chart over `Spec ν` such that the induced endomorphisms of the
strict chart and of its geometric generic fibre are isomorphisms and `τ` is bijective, and let
`h : StrictTraitGenericPointsWeaklyEtaleStatement` (the generic points of the strict target trait
are weakly étale, proved in the Library as `strictTraitGenericPointsWeaklyEtale`). For maps on the
vanishing cycles whose maps `Φ(u)` and actions are the transports of the functorial cones of
specialization `chartSpecializationCone Λ f h` (as for the system `chartConeSystem`),
`isChartTraitTransport_of_cone` proves
`IsChartTraitTransport`: the exchange is `exists_isTraitEndExchange`, the transport of stalks is an
isomorphism by `isIso_specialStalkTransport` (`isIso_traitEndStalkTransport`), and it intertwines
the stalk actions by `pointStalkAction_intertwining` with the relation
`traitEndThird_comp_map_intertwining` on the vanishing cycles
(`traitEndStalkTransport_intertwining`).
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

set_option maxHeartbeats 200000 in
/-- The transport of stalks at a point `x` of the strict special fibre with `x ≫ s = Spec τ ≫ x`,
where `s = traitEndSpecial` is the endomorphism of the strict special fibre induced by `g`, along
the third component of an exchange satisfying `IsTraitEndExchange` followed by the map
`Φ(Lπ^* κ)` of an isomorphism `κ` under functorial maps, is an isomorphism when `τ` is
bijective. -/
theorem isIso_traitEndStalkTransport (hτb : Function.Bijective τ)
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (hF : S.IsFunctorial)
    (B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (κ : L((g)^*⟦Λ⟧).obj B ≅ B') (t : TraitEndExchange ν νs τ hs hτ f g hg Λ B)
    (ht : IsTraitEndExchange ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ B t)
    (x : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (hx : x ≫ traitEndSpecial ν νs τ hs hτ f g hg = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    IsIso (specialStalkTransport Λ f (traitEndSpecial ν νs τ hs hτ f g hg)
      (C := vanishingCycles Λ (ι := endStrictRingHom k) f B)
      (C' := vanishingCycles Λ (ι := endStrictRingHom k) f B')
      (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
        S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom))
      x (Spec.map (CommRingCat.ofHom τ)) hx) := by
  have := isIso_spec_map_ofHom_of_bijective τ hτb
  have : IsIso (traitEndThird ν νs τ hs hτ f g hg Λ B t) := ht.2.2
  have : IsIso (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom)) :=
    isIso_map_of_isFunctorial hF Λ
      (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom) inferInstance
  have : IsIso (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
      S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom)) :=
    IsIso.comp_isIso
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
      Langlands.Henniart.Laumon.specialStalkTransport]
    isIso_specialStalkTransport Λ f (traitEndSpecial ν νs τ hs hτ f g hg)
      (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
        S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom))
      x (Spec.map (CommRingCat.ofHom τ)) hx

set_option maxHeartbeats 400000 in
/-- The transport of stalks at a point `x` of the strict special fibre with `x ≫ s = Spec τ ≫ x`,
where `s = traitEndSpecial` is the endomorphism of the strict special fibre induced by `g`, along
the third component of an exchange given by the transported cone triangles followed by the map
`Φ(Lπ^* κ)`, intertwines the stalk actions of `σ` and `σ'` at `x` whenever `σ' ∘ νΩ = νΩ ∘ σ` as
ring maps and both `σ` and `σ'` act on `x` through their residue maps (`hσ`, `hσ'`), for maps `Φ`
and actions given by the transports of the functorial cones of specialization
`chartSpecializationCone Λ f h` (under the weak-étaleness hypothesis
`h : StrictTraitGenericPointsWeaklyEtaleStatement`). -/
theorem traitEndStalkTransport_intertwining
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
    (κ : L((g)^*⟦Λ⟧).obj B ≅ B') (t : TraitEndExchange ν νs τ hs hτ f g hg Λ B)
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
    (x : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (hx : x ≫ traitEndSpecial ν νs τ hs hτ f g hg = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (σ σ' : Gal(endGenericClosure k/endField k))
    (hσσ' : σ'.toRingHom.comp νΩ = νΩ.comp σ.toRingHom)
    (hσ : x ≫ strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) =
      Spec.map (CommRingCat.ofHom
        (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) ≫ x)
    (hσ' : x ≫ strictChartSpecialGalois f σ' (strictRingGalois_comp_endStrictRingHom σ') =
      Spec.map (CommRingCat.ofHom
        (strictResidueGalois σ' : strictResidueRing k →+* strictResidueRing k)) ≫ x) :
    pointStalkAction Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f B)
        (S.act Λ B) x σ (strictRingGalois_comp_endStrictRingHom σ)
        (strictResidueGalois σ) hσ ≫
      specialStalkTransport Λ f (traitEndSpecial ν νs τ hs hτ f g hg)
        (C := vanishingCycles Λ (ι := endStrictRingHom k) f B)
        (C' := vanishingCycles Λ (ι := endStrictRingHom k) f B')
        (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
          S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom))
        x (Spec.map (CommRingCat.ofHom τ)) hx =
    specialStalkTransport Λ f (traitEndSpecial ν νs τ hs hτ f g hg)
        (C := vanishingCycles Λ (ι := endStrictRingHom k) f B)
        (C' := vanishingCycles Λ (ι := endStrictRingHom k) f B')
        (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
          S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom))
        x (Spec.map (CommRingCat.ofHom τ)) hx ≫
      pointStalkAction Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f B')
        (S.act Λ B') x σ' (strictRingGalois_comp_endStrictRingHom σ')
        (strictResidueGalois σ') hσ' := by
  have hM' := traitEndThird_comp_map_intertwining ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ h S hmap
    hact B B' κ.hom t h₃ hσσ'
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
      Langlands.Henniart.Laumon.specialStalkTransport,
      Langlands.Henniart.Laumon.pointStalkAction]
    pointStalkAction_intertwining Λ f (traitEndSpecial ν νs τ hs hτ f g hg) (S.act Λ B)
      (S.act Λ B')
      (traitEndThird ν νs τ hs hτ f g hg Λ B t ≫
        S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom))
      σ σ' (strictRingGalois_comp_endStrictRingHom σ) (strictRingGalois_comp_endStrictRingHom σ')
      (traitEndSpecial_galois ν νs νK νΩ τ hs hK hΩ hτ hσσ' f g hg) hM' x τ
      (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)
      (strictResidueGalois σ' : strictResidueRing k →+* strictResidueRing k) hx hσ hσ'
      (spec_map_ofHom_comm (strictResidueGalois_comp_comm νs νK νΩ τ hK hΩ hτ hσσ'))

set_option maxHeartbeats 800000 in
/-- **Transport of vanishing-cycles stalks along an automorphism of the end trait.** Given the
weak-étaleness hypothesis `h : StrictTraitGenericPointsWeaklyEtaleStatement`, if the
endomorphisms of the strict chart and of its geometric generic fibre induced by `g` are
isomorphisms, `τ` is bijective, `S` is functorial, and the maps `Φ(u)` and the actions of `S` are
the transports of the functorial cones of specialization `chartSpecializationCone Λ f h`, then
the transports of stalks along the exchange of vanishing-cycles triangles and the maps
`Φ(Lπ^* κ_i)` are isomorphisms intertwining the stalk actions of `σ` and `σ'` whenever
`σ' ∘ νΩ = νΩ ∘ σ` as ring maps and both act on the point through their residue maps. -/
theorem isChartTraitTransport_of_cone
    [@IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) f).total
      (traitNearbyModel (endStrictRingHom k) f).total (traitEndStrictChart ν νs hs f g hg)]
    [@IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) f).generic
      (traitNearbyModel (endStrictRingHom k) f).generic
      (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg)]
    (hτb : Function.Bijective τ)
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (hF : S.IsFunctorial)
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
    {I : Type*}
    (B B' : I → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (κ : ∀ i, L((g)^*⟦Λ⟧).obj (B i) ≅ B' i) :
    IsChartTraitTransport ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ S B B' κ := by
  intro i
  have key := exists_isTraitEndExchange ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ (B i) h
  obtain ⟨t, ht, h₃⟩ := key
  refine ⟨t, ht, fun x hx => ?_⟩
  intro m
  refine ⟨?_, fun σ σ' hσσ' hσ hσ' => ?_⟩
  · exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
        Langlands.Henniart.Laumon.specialStalkTransport]
      isIso_traitEndStalkTransport ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ hτb S hF (B i) (B' i) (κ i) t
        ht x hx
  · exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
        Langlands.Henniart.Laumon.specialStalkTransport,
        Langlands.Henniart.Laumon.pointStalkAction]
      traitEndStalkTransport_intertwining ν νs νK νΩ τ hs hK hΩ hτ f g hg Λ h S hmap hact (B i)
        (B' i) (κ i) t h₃ x hx σ σ' hσσ' hσ hσ'

end Langlands.Henniart.Laumon
