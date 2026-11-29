import Langlands.Correspondence.Laumon.NearbyCyclesRationalGaloisProof

/-!
# Proof of the Galois action on nearby cycles and on their stalks

This module proves `NearbyStalkGaloisStatement` by assembling the laws proved in the modules
`NearbyCyclesGaloisAction` (the exchange maps on the nearby cycles of the chart),
`NearbyCyclesGaloisStalk` (the moving maps, transports and coefficient actions on the stalks)
and `NearbyCyclesRationalGaloisProof` (the action at the lift of a rational point).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Composition

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- `nearbyCyclesAction_mul`, stated for an arbitrary isomorphism `c` equal to the composition
isomorphism of the pullbacks along the special-fibre automorphisms. -/
theorem nearbyCyclesAction_mul_of_eq (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (c : _)
    (hc : leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul (f := f) σ σ' hσ hσ' hσσ') =
      c) :
    nearbyCyclesAction Λ f B (σ * σ') hσσ' =
      c.hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbyCyclesAction Λ f B σ' hσ') ≫
        nearbyCyclesAction Λ f B σ hσ := by
  subst hc
  exact nearbyCyclesAction_mul Λ B σ σ' hσ hσ' hσσ'

variable {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)

set_option maxHeartbeats 100000 in
/-- `arithmeticNearbyStalkTransport_mul`, stated for an arbitrary isomorphism `c` equal to the
composition isomorphism of the pullbacks along the maps of spectra. -/
theorem arithmeticNearbyStalkTransport_mul_of_eq (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) ≫ x)
    (e : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τ') =
      Spec.map (CommRingCat.ofHom (τ.comp τ'))) (c : _)
    (hc : leftDerivedUpperStarCompOfEq Λ e = c) :
    arithmeticNearbyStalkTransport Λ B x (σ * σ') hσσ' (τ.comp τ') hxx' =
      c.hom.app _ ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          (arithmeticNearbyStalkTransport Λ B x σ' hσ' τ' hx') ≫
        arithmeticNearbyStalkTransport Λ B x σ hσ τ hx := by
  subst hc
  exact arithmeticNearbyStalkTransport_mul Λ B x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx' e

end Composition

/-- The exchange maps on the nearby cycles of the chart are invertible, natural, satisfy the
unit and composition laws and agree with the Galois-layer action on inertia; the moving maps on
the stalks are invertible, and the transports and coefficient actions on the stalks satisfy the
unit and composition laws. -/
theorem nearbyStalkGalois : NearbyStalkGaloisStatement.{u} := by
  refine ⟨rationalNearbyStalkGalois, ?_⟩
  intro Λ _ _ k _ A _ ι X f B
  refine ⟨fun σ hσ => isIso_nearbyCyclesAction Λ B σ hσ,
    fun h1 => ⟨strictChartSpecialGalois_one h1, nearbyCyclesAction_one Λ B h1⟩,
    fun σ σ' hσ hσ' hσσ' => ⟨strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ', ?_⟩,
    fun σ hI hσ => ⟨strictChartSpecialGalois_of_mem_fixingSubgroup σ hI hσ,
      nearbyCyclesAction_of_mem_fixingSubgroup Λ B σ hI hσ⟩,
    fun _ g σ hσ => nearbyCyclesAction_naturality Λ g σ hσ,
    fun F _ x => ⟨fun σ hσ => isIso_arithmeticNearbyStalkMove Λ B x σ hσ,
      fun σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx' => ⟨specMap_ofHom_comp_ofHom τ τ', ?_,
        arithmeticNearbyStalkAction_mul Λ B x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx'
          (specMap_ofHom_comp_ofHom τ τ')⟩,
      fun h1 hx1 => arithmeticNearbyStalkAction_one Λ B x h1 hx1⟩⟩
  -- The composition isomorphisms are replaced by variables, with all their arguments read off
  -- from the goal, and the composition laws are compared with the goal at these variables.
  · generalize hc : leftDerivedUpperStarCompOfEq Λ _ = c
    revert c
    exact id (nearbyCyclesAction_mul_of_eq Λ B σ σ' hσ hσ' hσσ')
  · generalize hc : leftDerivedUpperStarCompOfEq Λ _ = c
    revert c
    exact id (arithmeticNearbyStalkTransport_mul_of_eq Λ B x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx'
      (specMap_ofHom_comp_ofHom τ τ'))

end Langlands.Henniart.Laumon
