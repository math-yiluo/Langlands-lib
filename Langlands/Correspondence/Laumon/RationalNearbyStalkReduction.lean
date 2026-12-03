import Langlands.Correspondence.Laumon.RationalNearbyStalk
import Langlands.Correspondence.Laumon.PointStalkRationalizationSpans
import Langlands.Correspondence.Laumon.RationalNearbyStalkReductionStatement
import Langlands.Correspondence.Laumon.NearbyCyclesIntegralModelProof
import Langlands.Correspondence.Laumon.NearbyCyclesRationalizationProof
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.IntegralNearbyStalk
import Langlands.Sheaf.PointSectionsExtendScalarsProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeIntegralRational

/-!
# Rational nearby stalks from finite-level continuity

Rationalization of an integral model gives a continuous finite model for the nearby
stalk at a separably closed point whenever the integral stalk is finitely generated
and the actions on the reduced complexes have locally constant orbit maps.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

section Model

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} {ℓ : ℕ} [Fact ℓ.Prime]
  (E : FiniteIntermediateField ℓ)

set_option quotPrecheck false in
local notation "Λ₀" => Profinite.padicIntegersRingObj ℓ E.1
set_option quotPrecheck false in
local notation "Λ₁" => Profinite.continuousMapRingObj E.1
local notation "Λ₂" => Profinite.padicAlgClRingObj ℓ
set_option quotPrecheck false in
local notation "a₁" => padicIntegersRingObjToContinuousMapRingObj ℓ E
set_option quotPrecheck false in
local notation "a₂" => Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E
set_option quotPrecheck false in
local notation "Λᵣ" m => Profinite.integersModPowRingObj ℓ E.1 m
set_option quotPrecheck false in
local notation "reduce" m => L(Mod.extendScalars (integersModPowReduction X ℓ E.1 m))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
/-- A bounded below integral model with finitely generated nearby stalk and continuous
finite reductions gives the continuous finite model of the rational nearby stalk at a
separably closed point. -/
theorem isContinuousFiniteModelStalk_nearbyStalk_of_integralModel (n : ℤ)
    (K₀ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ₀ X))) (d : ℤ) (hd : K₀.IsGE d)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ₂ X))) (e : (ladicRationalization ℓ E X).obj K₀ ≅ K)
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (hι : ∀ σ : Gal(endGenericClosure k/endField k), (strictRingGalois σ).comp ι = ι)
    (τ : Gal(endGenericClosure k/endField k) → (F →+* F))
    (hx : ∀ σ, x ≫ strictChartSpecialGalois f σ (hι σ) = Spec.map (CommRingCat.ofHom (τ σ)) ≫ x)
    (hfin : Module.Finite (MonObj.Γ Λ₀) (nearbyStalkCohomology Λ₀ f K₀ x n))
    (hred : ∀ m : ℕ, IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map
        (arithmeticNearbyStalkAction (Λᵣ m) ((reduce m).obj K₀) x σ (hι σ) (τ σ) (hx σ))))
    (hone : arithmeticNearbyStalkAction Λ₂ K x (1 : Gal(endGenericClosure k/endField k))
      (hι 1) (τ 1) (hx 1) = 𝟙 _)
    (hmul : ∀ σ σ', arithmeticNearbyStalkAction Λ₂ K x (σ * σ')
        (hι (σ * σ')) (τ (σ * σ')) (hx (σ * σ')) =
      arithmeticNearbyStalkAction Λ₂ K x σ' (hι σ') (τ σ') (hx σ') ≫
        arithmeticNearbyStalkAction Λ₂ K x σ (hι σ) (τ σ) (hx σ)) :
    IsContinuousFiniteModelStalk ℓ (nearbyStalkCohomology Λ₂ f K x n)
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ n).map
          (arithmeticNearbyStalkAction Λ₂ K x σ (hι σ) (τ σ) (hx σ))) := by
  let K₁ := (L(Mod.extendScalars (padicIntegersToPadicSubfield X ℓ E))).obj K₀
  have : K₀.IsGE d := hd
  have hd₁ : K₁.IsGE d := isGE_leftDerivedFunctor_extendScalars_obj a₁ K₀ d
  have h := nearbyCyclesRationalization ℓ E k A ι X f
  have := h.1 K₀ d hd
  have := h.2 K₁ d hd₁
  have hspan := coefficientChangeStalkSpans_of_isIso E f
    Langlands.Sheaf.pointSectionsExtendScalars n
    (nearbyCyclesCoefficientMap (ι := ι) a₁ f K₀)
    (nearbyCyclesCoefficientMap (ι := ι) a₂ f K₁ ≫
      ((traitNearbyModel ι f).nearbyCycles Λ₂).map
        (L((strictChartProjection ι f)^*⟦Λ₂⟧).map e.hom)) x
  have hcont := isOpen_nearbyStalk_integral E.1 n K₀ x hι τ hx hred
  exact isContinuousFiniteModelStalk_nearbyStalk_of_model a₁ a₂ n
    (exists_norm_le_one_Γ_map_rationalization E) K₀ K e x hι τ hx hfin hspan hcont hone hmul

end Model

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- The arithmetic rational nearby stalk has a continuous finite model given the finite-level
stalk assertions. -/
theorem rationalNearbyStalkReduction : RationalNearbyStalkReductionStatement.{u} := by
  intro hF k _ _ X f _ _ ℓ _ hℓ x₀ hx₀ K hK n
  have hX : IsNoetherian X := isNoetherian_of_endRing_chart f
  have : TopologicalSpace.NoetherianSpace X := @IsNoetherian.noetherianSpace X hX
  obtain ⟨E, B, e, -, -, hB, -⟩ :=
    nearbyCyclesIntegralModel ℓ X 1 0 (fun _ ↦ K) (fun _ ↦ hK) Fin.elim0 Fin.elim0 Fin.elim0
  let K₀ := B 0
  obtain ⟨hcompl, hbc, d, hd⟩ := hB 0
  have hfin := moduleFinite_nearbyStalkCohomology_integral f hF ℓ hℓ x₀ hx₀ E K₀ hcompl hbc n
  have hG := rationalNearbyStalkGalois (Profinite.padicAlgClRingObj ℓ) k X f K x₀ hx₀
  let residueField := (isField_strictResidueRing (k := k)).toField
  have hSep : @IsSepClosed (strictResidueRing k) residueField :=
    isSepClosed_strictResidueRing (k := k)
  unfold rationalNearbyStalkAction
  refine @isContinuousFiniteModelStalk_nearbyStalk_of_integralModel k (_) (endRing k) (_)
    (endStrictRingHom k) X f ℓ (_) E n K₀ d hd K (e 0)
    (strictResidueRing k) residueField hSep (rationalStrictChartPoint x₀ hx₀)
    strictRingGalois_comp_endStrictRingHom (strictResidueGalois (k := k))
    (rationalStrictChartPoint_galois x₀ hx₀) hfin ?_ hG.1 hG.2
  intro m
  exact ((hF k X f).1 (integersModPow ℓ E.1 m)
    (isUnit_ringChar_integersModPow ℓ hℓ E.1 m) _
    (boundedConstructible_derivedExtendScalars_integersModPowReduction X ℓ E.1 m K₀ hbc)
    x₀ hx₀ n).2

end Langlands.Henniart.Laumon
