import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AdjunctionShift
import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.NearbyStalkInertia

/-!
# Laws of the stalk action induced by maps on a complex on the special fibre

`pointStalkAction` forms, from maps `act σ : L(s_σ)^* C ⟶ C` on a complex `C` on the special
fibre of a strict chart, an action on the coefficient complex of the stalk of `C` at a point, as
`arithmeticNearbyStalkAction` is formed from `nearbyCyclesAction`. This module proves for it the
laws that the module `NearbyCyclesGaloisStalk` proves for the nearby cycles, from the
corresponding laws of `act`:

* the composition law (`pointStalkAction_mul`) when `act` satisfies the composition law of
  `IsVanishingCyclesAction`, and the unit law (`pointStalkAction_eq_id_of_eq`) when `act 1` is
  the identity isomorphism `L(𝟙)^* ≅ 𝟭`;
* on an element `σ` acting on the special fibre by the identity and on the point by the identity,
  the stalk action is the image under the stalk and section functors of the endomorphism
  `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` (`pointStalkAction_eq_of_eq_id`).

At the lift of a rational point these give the laws of a left action of the whole Galois group
on the stalk cohomology (`homology_rationalPointStalkAction_one`,
`homology_rationalPointStalkAction_mul`) and, on the inertia group, the expression of the action
on the stalk cohomology through the stalk of the endomorphism above
(`homology_rationalPointStalkAction_eq_of_mem_inertia`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Point

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f))))
  (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)

/-- The semilinear transport `L(Spec τ)^* Lx^* C ⟶ Lx^* C` from which `pointStalkAction` is
formed. -/
def pointStalkSemilinearTransport (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶ L((x)^*⟦Λ⟧).obj C :=
  (leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x).inv.app _ ≫
    eqToHom (congrArg (fun y : Spec (.of F) ⟶ strictChartSpecial ι f => (L((y)^*⟦Λ⟧)).obj C)
      hx.symm) ≫
    ((leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ)).hom.app _ ≫
      L((x)^*⟦Λ⟧).map (act σ hσ))

/-- `pointStalkAction` is the image under the derived coefficient sections of the adjoint of the
semilinear transport. -/
theorem pointStalkAction_eq_transport (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
          ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
              (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
            L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
              ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
                (L((x)^*⟦Λ⟧).obj C)) ≫
            pointStalkSemilinearTransport Λ C act x σ hσ τ hx)) :=
  rfl

set_option maxHeartbeats 200000 in
/-- The transport is the pullback comparison of the square `x ≫ s_σ = Spec τ ≫ x` followed by
`Lx^*` of `act σ`. -/
theorem pointStalkSemilinearTransport_eq (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkSemilinearTransport Λ C act x σ hσ τ hx =
      (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map (act σ hσ) := by
  rw [pullbackSquareComparison_hom_app]
  unfold pointStalkSemilinearTransport
  simp only [Category.assoc]

set_option maxHeartbeats 200000 in
/-- The composition law of the transports, from the composition law of `act`. -/
theorem pointStalkSemilinearTransport_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) ≫ x)
    (e : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom τ') =
      Spec.map (CommRingCat.ofHom (τ.comp τ')))
    (es : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
      strictChartSpecialGalois f (σ * σ') hσσ')
    (hA : act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ es).hom.app C ≫
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ) :
    pointStalkSemilinearTransport Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx' =
      (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          (pointStalkSemilinearTransport Λ C act x σ' hσ' τ' hx') ≫
        pointStalkSemilinearTransport Λ C act x σ hσ τ hx :=
  transport_comp_aux (pullbackSquareComparison Λ (CommSq.mk hx))
    (pullbackSquareComparison Λ (CommSq.mk hx')) (pullbackSquareComparison Λ (CommSq.mk hxx'))
    (leftDerivedUpperStarCompOfEq Λ e) (leftDerivedUpperStarCompOfEq Λ es)
    C (L((x)^*⟦Λ⟧).obj C) rfl (act σ hσ) (act σ' hσ') (act (σ * σ') hσσ')
    (pointStalkSemilinearTransport Λ C act x σ hσ τ hx)
    (pointStalkSemilinearTransport Λ C act x σ' hσ' τ' hx')
    (pointStalkSemilinearTransport Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx')
    (heq_of_eq (pointStalkSemilinearTransport_eq Λ C act x σ hσ τ hx))
    (heq_of_eq (pointStalkSemilinearTransport_eq Λ C act x σ' hσ' τ' hx'))
    (heq_of_eq (pointStalkSemilinearTransport_eq Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx'))
    (pullbackSquareComparison_hom_app_paste_of_eq Λ _ _ e es _ _)
    hA

set_option maxHeartbeats 400000 in
/-- **The composition law of the stalk action**, from the composition law of `act`. -/
theorem pointStalkAction_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) (τ τ' : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hx' : x ≫ strictChartSpecialGalois f σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x)
    (hxx' : x ≫ strictChartSpecialGalois f (σ * σ') hσσ' =
      Spec.map (CommRingCat.ofHom (τ.comp τ')) ≫ x)
    (es : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
      strictChartSpecialGalois f (σ * σ') hσσ')
    (hA : act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ es).hom.app C ≫
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ) :
    pointStalkAction Λ f C act x (σ * σ') hσσ' (τ.comp τ') hxx' =
      pointStalkAction Λ f C act x σ' hσ' τ' hx' ≫ pointStalkAction Λ f C act x σ hσ τ hx :=
  let e := specMap_ofHom_comp_ofHom τ τ'
  stalkAction_comp_aux (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ'))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ')))))
    (leftDerivedUpperStarCompOfEq Λ e)
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) (L((x)^*⟦Λ⟧).obj C) rfl
    (pointStalkSemilinearTransport Λ C act x σ hσ τ hx)
    (pointStalkSemilinearTransport Λ C act x σ' hσ' τ' hx')
    (pointStalkSemilinearTransport Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx')
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (L((x)^*⟦Λ⟧).obj C)) ≫
      pointStalkSemilinearTransport Λ C act x σ hσ τ hx)
    (L((Spec.map (CommRingCat.ofHom τ'))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (L((x)^*⟦Λ⟧).obj C)) ≫
      pointStalkSemilinearTransport Λ C act x σ' hσ' τ' hx')
    (L((Spec.map (CommRingCat.ofHom (τ.comp τ')))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (L((x)^*⟦Λ⟧).obj C)) ≫
      pointStalkSemilinearTransport Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx')
    HEq.rfl HEq.rfl HEq.rfl
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        pointStalkSemilinearTransport Λ C act x σ hσ τ hx))
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ')))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom τ'))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        pointStalkSemilinearTransport Λ C act x σ' hσ' τ' hx'))
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ
          (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ'))))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom (τ.comp τ')))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        pointStalkSemilinearTransport Λ C act x (σ * σ') hσσ' (τ.comp τ') hxx'))
    HEq.rfl HEq.rfl HEq.rfl
    (pointStalkAction Λ f C act x σ hσ τ hx) (pointStalkAction Λ f C act x σ' hσ' τ' hx')
    (pointStalkAction Λ f C act x (σ * σ') hσσ' (τ.comp τ') hxx') rfl rfl rfl
    (pointStalkSemilinearTransport_mul Λ C act x σ σ' hσ hσ' hσσ' τ τ' hx hx' hxx' e es hA)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc' Λ e
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ')))
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom (τ.comp τ'))))
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)))

set_option maxHeartbeats 400000 in
/-- **The unit law of the stalk action**, for a ring map `τ` equal to the identity, when `act 1`
is the identity isomorphism `L(𝟙)^* ≅ 𝟭`. -/
theorem pointStalkAction_eq_id_of_eq
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι)
    (τ : F →+* F) (hx1 : x ≫ strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k))
      h1 = Spec.map (CommRingCat.ofHom τ) ≫ x) (hτ : τ = RingHom.id F)
    (e1 : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _)
    (hA : act 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e1) ≫
      (leftDerivedUpperStarId Λ _).hom.app C) :
    pointStalkAction Λ f C act x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1 = 𝟙 _ :=
  map_homEquiv_eq_id_of_eq_id_of_heq Λ
    (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))) (specMap_ofHom_eq_id_of_eq hτ)
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) rfl
    (pointStalkSemilinearTransport Λ C act x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1)
    ((pointStalkSemilinearTransport_eq Λ C act x (1 : Gal(endGenericClosure k/endField k)) h1
      τ hx1).trans
      (pullbackSquareComparison_hom_app_comp_map_of_eq_id Λ (specMap_ofHom_eq_id_of_eq hτ)
        e1 _ _ hA))
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (L((x)^*⟦Λ⟧).obj C)) ≫
      pointStalkSemilinearTransport Λ C act x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1)
    HEq.rfl
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ
          (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj C)) ≫
        pointStalkSemilinearTransport Λ C act x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1))
    HEq.rfl
    (pointStalkAction Λ f C act x (1 : Gal(endGenericClosure k/endField k)) h1 τ hx1) rfl

set_option maxHeartbeats 400000 in
/-- **The stalk action of an element acting trivially on the special fibre.** If `s_σ = 𝟙` and
`τ` is the identity, the stalk action of `σ` is the image under `RΓ ∘ Rπ_* ∘ Lx^*` of the
endomorphism `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ`. -/
theorem pointStalkAction_eq_of_eq_id (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hτ : τ = RingHom.id F) (es : strictChartSpecialGalois f σ hσ = 𝟙 _) :
    pointStalkAction Λ f C act x σ hσ τ hx =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map
          (L((x)^*⟦Λ⟧).map
            ((leftDerivedUpperStarId Λ _).inv.app C ≫
              eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫ act σ hσ))) := by
  have hact : act σ hσ = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es) ≫
      (leftDerivedUpperStarId Λ _).hom.app C ≫ ((leftDerivedUpperStarId Λ _).inv.app C ≫
        eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫ act σ hσ) := by
    simp only [Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have htr := (pointStalkSemilinearTransport_eq Λ C act x σ hσ τ hx).trans
    (pullbackSquareComparison_hom_app_comp_map_of_eq_id_comp Λ (specMap_ofHom_eq_id_of_eq hτ)
      es (CommSq.mk hx) (act σ hσ) _ hact)
  rw [pointStalkAction_eq_transport]
  exact congrArg (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (homEquiv_comp_eq_map_of_eq_id Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))
      (specMap_ofHom_eq_id_of_eq hτ) _ _ htr)

end Point

section Rational

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))

/-- The unit law of the action at the lift of a rational point. -/
theorem rationalPointStalkAction_one
    (h1 : ∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp
        (endStrictRingHom k) = endStrictRingHom k,
      ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
        act 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e) ≫
          (leftDerivedUpperStarId Λ _).hom.app C) :
    rationalPointStalkAction Λ C act x₀ hx₀ 1 = 𝟙 _ := by
  obtain ⟨e1, hA⟩ := h1
    (strictRingGalois_comp_endStrictRingHom (1 : Gal(endGenericClosure k/endField k)))
  exact pointStalkAction_eq_id_of_eq Λ C act (rationalStrictChartPoint (f := f) x₀ hx₀)
    (strictRingGalois_comp_endStrictRingHom (1 : Gal(endGenericClosure k/endField k))) _
    (rationalStrictChartPoint_galois x₀ hx₀ (1 : Gal(endGenericClosure k/endField k)))
    strictResidueGalois_one e1 hA

/-- The composition law of the action at the lift of a rational point. -/
theorem rationalPointStalkAction_mul
    (hmul : ∀ (σ σ' : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
      (hσ' : (strictRingGalois σ').comp (endStrictRingHom k) = endStrictRingHom k)
      (hσσ' : (strictRingGalois (σ * σ')).comp (endStrictRingHom k) = endStrictRingHom k),
      ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
          strictChartSpecialGalois f (σ * σ') hσσ',
        act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ)
    (σ σ' : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction Λ C act x₀ hx₀ (σ * σ') =
      rationalPointStalkAction Λ C act x₀ hx₀ σ' ≫ rationalPointStalkAction Λ C act x₀ hx₀ σ := by
  obtain ⟨es, hA⟩ := hmul σ σ' (strictRingGalois_comp_endStrictRingHom σ)
    (strictRingGalois_comp_endStrictRingHom σ') (strictRingGalois_comp_endStrictRingHom (σ * σ'))
  have hxx' := rationalStrictChartPoint_galois x₀ hx₀ (σ * σ')
  rw [strictResidueGalois_mul] at hxx'
  have h := pointStalkAction_mul Λ C act (rationalStrictChartPoint (f := f) x₀ hx₀) σ σ'
    (strictRingGalois_comp_endStrictRingHom σ) (strictRingGalois_comp_endStrictRingHom σ')
    (strictRingGalois_comp_endStrictRingHom (σ * σ')) (strictResidueGalois (k := k) σ)
    (strictResidueGalois (k := k) σ') (rationalStrictChartPoint_galois x₀ hx₀ σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ') hxx' es hA
  unfold rationalPointStalkAction
  rw [← h]
  congr 1
  exact strictResidueGalois_mul σ σ'

set_option maxHeartbeats 400000 in
/-- **The inertia group on the stalk at a rational point.** For `σ` fixing `K^nr`, the action at
the lift of a rational point is the image under `RΓ ∘ Rπ_* ∘ Lx^*` of the endomorphism
`C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ`. -/
theorem rationalPointStalkAction_eq_of_mem_inertia (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (es : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _) :
    rationalPointStalkAction Λ C act x₀ hx₀ σ =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        (R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Λ⟧).map
          (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
            ((leftDerivedUpperStarId Λ _).inv.app C ≫
              eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫
              act σ (strictRingGalois_comp_endStrictRingHom σ)))) :=
  pointStalkAction_eq_of_eq_id Λ C act (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)
    ((mem_fixingSubgroup_iff_strictResidueGalois_eq_id σ).1 hI) es

variable (n : ℤ)

/-- The unit law of the action on the stalk cohomology at the lift of a rational point. -/
theorem homology_rationalPointStalkAction_one
    (h1 : ∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp
        (endStrictRingHom k) = endStrictRingHom k,
      ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
        act 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e) ≫
          (leftDerivedUpperStarId Λ _).hom.app C) :
    (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ 1) =
      𝟙 _ :=
  (congrArg (DerivedCategory.homologyFunctor _ n).map
    (rationalPointStalkAction_one Λ C act x₀ hx₀ h1)).trans
    ((DerivedCategory.homologyFunctor _ n).map_id _)

/-- The composition law of the action on the stalk cohomology at the lift of a rational point. -/
theorem homology_rationalPointStalkAction_mul
    (hmul : ∀ (σ σ' : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
      (hσ' : (strictRingGalois σ').comp (endStrictRingHom k) = endStrictRingHom k)
      (hσσ' : (strictRingGalois (σ * σ')).comp (endStrictRingHom k) = endStrictRingHom k),
      ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
          strictChartSpecialGalois f (σ * σ') hσσ',
        act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ)
    (σ σ' : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction Λ C act x₀ hx₀ (σ * σ')) =
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ') ≫
        (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) :=
  (congrArg (DerivedCategory.homologyFunctor _ n).map
    (rationalPointStalkAction_mul Λ C act x₀ hx₀ hmul σ σ')).trans
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _)

set_option maxHeartbeats 200000 in
/-- For `σ` fixing `K^nr`, the map induced by `σ` on the stalk cohomology at the lift of a
rational point is the map induced on `Hⁿ RΓ(Spec ℤ, Rπ_* -)` by the stalk of the endomorphism
`C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ`. -/
theorem homology_rationalPointStalkAction_eq_of_mem_inertia
    (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (es : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _) :
    (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) =
      pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((leftDerivedUpperStarId Λ _).inv.app C ≫
            eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫
            act σ (strictRingGalois_comp_endStrictRingHom σ))) n :=
  congrArg _ (rationalPointStalkAction_eq_of_mem_inertia Λ C act x₀ hx₀ σ hI es)

end Rational

/-- The composition isomorphism of derived pullbacks along a factorization commutes with the
shifts. -/
instance commShift_leftDerivedUpperStarCompOfEq_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y Z : Scheme.{u}} {p : X ⟶ Y} {q : Y ⟶ Z} {pq : X ⟶ Z} (h : p ≫ q = pq) :
    NatTrans.CommShift (leftDerivedUpperStarCompOfEq Λ h).hom ℤ := by
  subst h
  exact inferInstanceAs (NatTrans.CommShift (leftDerivedUpperStarComp Λ p q).hom ℤ)

end Langlands.Henniart.Laumon
