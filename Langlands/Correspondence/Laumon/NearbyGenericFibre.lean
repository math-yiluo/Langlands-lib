import Langlands.Correspondence.Laumon.NearbySpecialization
import WeilConjectures.SixFunctors.NearbyCycles.UniversalHomeomorphismExchange
import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange

/-!
# Nearby cycles with an algebraically closed generic field

The nearby cycles of a strict chart are formed with the separable generic closure `Ω_s`. This
module forms them with its algebraic closure `Ω_a`, with the same total space, special fibre and
source, and states that the exchange `Ψ_s ⟶ Ψ_a` for the base change of `Spec Ω_a ⟶ Spec Ω_s`
is invertible and compatible with the lifted Galois actions, specialization and every change of
coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

section Model

variable (k) in
/-- The algebraic closure `Ω_a` of the separable generic closure `Ω_s = endGenericClosure k`. -/
def algebraicGenericClosure : Type u :=
  AlgebraicClosure (endGenericClosure k)

/-- The field structure of `Ω_a`. -/
instance : Field (algebraicGenericClosure k) :=
  AlgebraicClosure.instField (endGenericClosure k)

/-- The inclusion `Ω_s ⟶ Ω_a`. -/
instance : Algebra (endGenericClosure k) (algebraicGenericClosure k) :=
  AlgebraicClosure.instAlgebra (endGenericClosure k)

/-- The inclusion `K^nr ⟶ Ω_a`, through `Ω_s`. -/
instance : Algebra (endUnramifiedField k) (algebraicGenericClosure k) :=
  AlgebraicClosure.instAlgebra (endGenericClosure k)

/-- `K^nr ⟶ Ω_a` is the composite `K^nr ⟶ Ω_s ⟶ Ω_a`. -/
theorem algebraMap_unramified_algebraicGenericClosure :
    algebraMap (endUnramifiedField k) (algebraicGenericClosure k) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp
        (algebraMap (endUnramifiedField k) (endGenericClosure k)) :=
  RingHom.ext fun _ => rfl

variable (k) in
/-- The map `Spec Ω_a ⟶ Spec Ω_s`. -/
abbrev genericClosureInclusion :
    Spec (.of (algebraicGenericClosure k)) ⟶ Spec (.of (endGenericClosure k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (endGenericClosure k) (algebraicGenericClosure k)))

/-- `Spec Ω_a ⟶ Spec Ω_s ⟶ Spec K^nr` is the structure map of `Spec Ω_a`. -/
theorem genericClosureInclusion_comp :
    genericClosureInclusion k ≫
        Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (algebraicGenericClosure k))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, algebraMap_unramified_algebraicGenericClosure]

variable {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The geometric generic fibre `(X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_a`. -/
abbrev algebraicNearbyGeneric : Scheme.{u} :=
  pullback (strictChartGenericPoint ι f)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (endUnramifiedField k) (algebraicGenericClosure k))))

/-- The nearby-cycles model of the chart with geometric generic fibre over `Ω_a`. -/
def algebraicTraitNearbyModel : NearbyCyclesModel (strictChart ι f) (strictChartSpecial ι f) :=
  (strictChartModel ι f).galoisLayer (strictChartGenericPoint ι f) (algebraicGenericClosure k)

/-- The map of geometric generic fibres over `Spec Ω_a ⟶ Spec Ω_s`. -/
def algebraicGenericFibreMap : algebraicNearbyGeneric ι f ⟶ traitNearbyGeneric ι f :=
  pullback.map _ _ _ _ (𝟙 _) (genericClosureInclusion k) (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id])
    (by rw [Category.comp_id]; exact genericClosureInclusion_comp.symm)

/-- The map of geometric generic fibres lies over the identity of `X^nr ×_{S^nr} Spec K^nr`. -/
@[reassoc]
theorem algebraicGenericFibreMap_fst :
    algebraicGenericFibreMap ι f ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The morphism of models `M_a ⟶ M_s` over the identities: the identity of total spaces and the
map `algebraicGenericFibreMap` of geometric generic fibres. -/
def algebraicGenericFibreHom :
    (algebraicTraitNearbyModel ι f).Hom (traitNearbyModel ι f) (𝟙 _) (𝟙 _) where
  total := 𝟙 _
  generic := algebraicGenericFibreMap ι f
  comm_j := (algebraicGenericFibreMap_fst_assoc ι f _).trans (Category.comp_id _).symm
  comm_i := (Category.id_comp _).trans (Category.comp_id _).symm
  comm_ε := (algebraicGenericFibreMap_fst_assoc ι f _).trans (Category.comp_id _).symm

end Model

section Galois

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

/-- A lift `τ` of `σ` to `Ω_a` restricts on `K^nr` to `unramifiedGalois σ`. -/
theorem lift_algebraMap_unramified (σ : Gal(endGenericClosure k/endField k))
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    Spec.map (CommRingCat.ofHom τ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (algebraicGenericClosure k))) =
      Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (algebraicGenericClosure k))) ≫
        Spec.map (CommRingCat.ofHom (unramifiedGalois σ)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  rw [algebraMap_unramified_algebraicGenericClosure, ← RingHom.comp_assoc, hτ,
    RingHom.comp_assoc, RingHom.comp_assoc]
  congr 1

variable (f) in
/-- The automorphism of the geometric generic fibre over `Ω_a` given by `σ` and a lift `τ` of `σ`
to `Ω_a`. -/
def algebraicNearbyGenericGalois (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    algebraicNearbyGeneric ι f ⟶ algebraicNearbyGeneric ι f :=
  pullback.map _ _ _ _ (strictChartGenericGalois f σ hσ) (Spec.map (CommRingCat.ofHom τ))
    (Spec.map (CommRingCat.ofHom (unramifiedGalois σ)))
    (pullback.lift_snd _ _ _).symm (lift_algebraMap_unramified σ τ hτ).symm

variable (f) in
/-- The automorphism of the model `M_a` induced by `σ` and a lift `τ` of `σ` to `Ω_a`. -/
def algebraicTraitNearbyModelGalois (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    (algebraicTraitNearbyModel ι f).Hom (algebraicTraitNearbyModel ι f)
      (strictChartGalois f σ hσ) (strictChartSpecialGalois f σ hσ) where
  total := strictChartGalois f σ hσ
  generic := algebraicNearbyGenericGalois f σ hσ τ hτ
  comm_j := by
    change algebraicNearbyGenericGalois f σ hσ τ hτ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pullback.fst _ _ ≫ pullback.fst _ _) ≫ strictChartGalois f σ hσ
    rw [algebraicNearbyGenericGalois, pullback.lift_fst_assoc, Category.assoc,
      strictChartGenericGalois_fst, Category.assoc]
  comm_i := strictChartSpecialGalois_fst σ hσ
  comm_ε := by
    change algebraicNearbyGenericGalois f σ hσ τ hτ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pullback.fst _ _ ≫ pullback.fst _ _) ≫ strictChartGalois f σ hσ
    rw [algebraicNearbyGenericGalois, pullback.lift_fst_assoc, Category.assoc,
      strictChartGenericGalois_fst, Category.assoc]

end Galois

section Cycles

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

variable (ι) in
/-- The generic-fibre comparison `Ψ_s K ⟶ Ψ_a K` for a complex `K` on `X^nr`: the pullback
exchange of `algebraicGenericFibreHom`, with the identifications `L(𝟙)^* ≅ 𝟭`. -/
def nearbyGenericFibreComparison
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    ((traitNearbyModel ι f).nearbyCycles Λ).obj K ⟶
      ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).obj K :=
  (leftDerivedUpperStarId Λ (strictChartSpecial ι f)).inv.app _ ≫
    ((algebraicGenericFibreHom ι f).pullbackExchange Λ).app K ≫
    ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map
      ((leftDerivedUpperStarId Λ (strictChart ι f)).hom.app K)

/-- Specialization `Li^* K ⟶ Ψ_a K` on the model `M_a`, using `ε = j ≫ id`. -/
def algebraicChartSpecialization
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).obj K ⟶
      ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).obj K :=
  let M := algebraicTraitNearbyModel ι f
  have h : M.j ≫ 𝟙 (strictChart ι f) = M.ε := Category.comp_id M.j
  M.twistSpecializationMap Λ
    ((leftDerivedUpperStarCompOfEq Λ h).app K ≪≫
      L((M.j)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarId Λ (strictChart ι f)).app K))

/-- The action of `σ`, with the lift `τ` to `Ω_a`, on the nearby cycles `Ψ_a(B^nr)`. -/
def algebraicNearbyCyclesAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        (((algebraicTraitNearbyModel ι f).nearbyCycles Λ).obj (strictChartPullback Λ ι f B)) ⟶
      ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).obj (strictChartPullback Λ ι f B) :=
  ((algebraicTraitNearbyModelGalois f σ hσ τ hτ).pullbackExchange Λ).app
      (strictChartPullback Λ ι f B) ≫
    ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map
      ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)

end Cycles

/-- The nearby cycles formed with `Ω_s` and with `Ω_a` are identified by the invertible
generic-fibre comparison, compatibly with the lifted Galois actions, specialization and changes
of coefficients; every arithmetic automorphism of `Ω_s` has a unique lift to `Ω_a`. -/
def NearbyGenericFibreComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k],
    (∀ σ : Gal(endGenericClosure k/endField k),
      ∃! τ : algebraicGenericClosure k →+* algebraicGenericClosure k,
        τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
          (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) ∧
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
      (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X : Scheme.{u})
      (f : X ⟶ Spec (.of A)),
      (∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
          Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))),
        IsIso (nearbyGenericFibreComparison Λ ι f K)) ∧
      (∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X)))
          (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
          (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
          (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
            (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom),
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B)) ≫
          algebraicNearbyCyclesAction Λ f B σ hσ τ hτ =
        nearbyCyclesAction Λ f B σ hσ ≫
          nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B)) ∧
      (∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
          Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))),
        chartSpecialization Λ f K ≫ nearbyGenericFibreComparison Λ ι f K =
          algebraicChartSpecialization Λ f K) ∧
      ∀ (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
        (a : Λ ⟶ Λ') [IsMonHom a]
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
          Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))),
        (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
            (nearbyGenericFibreComparison Λ ι f K) ≫
          (algebraicTraitNearbyModel ι f).extendScalarsComparison a K =
        chartNearbyCyclesCoefficientMap f a K ≫
          nearbyGenericFibreComparison Λ' ι f
            ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)

end Langlands.Henniart.Laumon
