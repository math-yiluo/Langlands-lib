import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.NearbyCyclesReductionProof
import Langlands.Correspondence.Laumon.DerivedCompleteSectionsFinite
import Langlands.Correspondence.Laumon.StrictChartNoetherian
import Langlands.CategoryTheory.FiniteTriangleCohomology
import Langlands.Correspondence.Laumon.IntegralNearbyVanishingStalkReductionStatement
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionConstructible
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.TateTwist.FiniteRootsOfUnity

/-!
# Finite generation of integral nearby and vanishing stalks

The integral stalk complexes of a derived complete bounded constructible input are
derived complete. Finiteness of the cohomology after reduction at each positive power
of `ℓ` follows from the finite-level stalk assertion and the vanishing-cycles triangle.
The criterion `derivedCompleteSectionsFinite` gives finite generation of their cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Langlands.CategoryTheory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  [LocallyOfFiniteType f] [QuasiCompact f]

theorem isNoetherian_of_endRing_chart (f : X ⟶ Spec (.of (endRing k))) [LocallyOfFiniteType f]
    [QuasiCompact f] : IsNoetherian X :=
  isNoetherian_of_locallyOfFiniteType f

theorem derivedCompleteIntegers_chart (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B) :
    derivedCompleteIntegers ℓ E.1 (strictChartSpecial ι f)
        (L(((traitNearbyModel ι f).i)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).obj
          (strictChartPullback (Profinite.padicIntegersRingObj ℓ E.1) ι f B)) ∧
      derivedCompleteIntegers ℓ E.1 (strictChartSpecial ι f)
        (chartNearbyCycles (Profinite.padicIntegersRingObj ℓ E.1) ι f B) := by
  have h₀ := isNoetherian_of_endRing_chart f
  have h₁ := isNoetherian_strictChart ι f
  have h₂ := isNoetherian_strictChartSpecial ι f
  have h₃ := isNoetherian_traitNearbyModel_generic ι f
  have : CompactSpace X := h₀.toCompactSpace
  have : QuasiSeparatedSpace X :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ h₀.toIsLocallyNoetherian
  have : CompactSpace (strictChart ι f) := h₁.toCompactSpace
  have : QuasiSeparatedSpace (strictChart ι f) :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ h₁.toIsLocallyNoetherian
  have : CompactSpace (traitNearbyModel ι f).total := h₁.toCompactSpace
  have : QuasiSeparatedSpace (traitNearbyModel ι f).total :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ h₁.toIsLocallyNoetherian
  have : CompactSpace (strictChartSpecial ι f) := h₂.toCompactSpace
  have : QuasiSeparatedSpace (strictChartSpecial ι f) :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ h₂.toIsLocallyNoetherian
  have : CompactSpace (traitNearbyModel ι f).generic := h₃.toCompactSpace
  have : QuasiSeparatedSpace (traitNearbyModel ι f).generic :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ h₃.toIsLocallyNoetherian
  have hp := derivedCompleteIntegers_leftDerivedUpperStar_obj (strictChartProjection ι f) hB
  exact ⟨derivedCompleteIntegers_leftDerivedUpperStar_obj (traitNearbyModel ι f).i hp,
    derivedCompleteIntegers_leftDerivedUpperStar_obj (traitNearbyModel ι f).i
      (derivedCompleteIntegers_rightDerivedLowerStar_obj (traitNearbyModel ι f).j
        (derivedCompleteIntegers_leftDerivedUpperStar_obj (traitNearbyModel ι f).ε hp))⟩

theorem derivedCompleteIntegers_vanishingCycles (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B) :
    derivedCompleteIntegers ℓ E.1 (strictChartSpecial ι f)
      (vanishingCycles (Profinite.padicIntegersRingObj ℓ E.1) (ι := ι) f B) :=
  have h := derivedCompleteIntegers_chart f ι ℓ E B hB
  derivedCompleteIntegers_ext₂ _ (Pretriangulated.rot_of_distTriang _ (chosenCoconeTriangle_distinguished _)) h.2
    (derivedCompleteIntegers_shift h.1 1)

theorem derivedCompleteIntegers_arithmeticNearbyStalkSections (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    derivedCompleteIntegers ℓ E.1 specZ
      (arithmeticNearbyStalkSections (Profinite.padicIntegersRingObj ℓ E.1) B x) :=
  have : CompactSpace (strictChartSpecial ι f) := (isNoetherian_strictChartSpecial ι f).toCompactSpace
  have : QuasiSeparatedSpace (strictChartSpecial ι f) :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_strictChartSpecial ι f).toIsLocallyNoetherian
  derivedCompleteIntegers_rightDerivedLowerStar_obj _
    (derivedCompleteIntegers_leftDerivedUpperStar_obj x (derivedCompleteIntegers_chart f ι ℓ E B hB).2)

theorem derivedCompleteIntegers_vanishingStalkSections (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    derivedCompleteIntegers ℓ E.1 specZ
      (R((toSpecZ (Spec (.of F)))_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).obj
        (L((x)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).obj
          (vanishingCycles (Profinite.padicIntegersRingObj ℓ E.1) (ι := ι) f B))) :=
  have : CompactSpace (strictChartSpecial ι f) := (isNoetherian_strictChartSpecial ι f).toCompactSpace
  have : QuasiSeparatedSpace (strictChartSpecial ι f) :=
    @IsLocallyNoetherian.quasiSeparatedSpace _ (isNoetherian_strictChartSpecial ι f).toIsLocallyNoetherian
  derivedCompleteIntegers_rightDerivedLowerStar_obj _
    (derivedCompleteIntegers_leftDerivedUpperStar_obj x
      (derivedCompleteIntegers_vanishingCycles f ι ℓ E B hB))

/-- Reduction modulo `ℓⁿ` commutes with the direct image to `Spec ℤ` of the pullback to a point:
`(Rπ_* Lx^* C) ⊗^L 𝒪/ℓⁿ ≅ Rπ_* Lx^* (C ⊗^L 𝒪/ℓⁿ)`. -/
def pointSectionsReductionIso (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] (n : ℕ) {Y : Scheme.{u}} {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ Y)
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y))) :
    L(Mod.extendScalars (integersModPowReduction specZ ℓ E n)).obj
        (R((toSpecZ (Spec (.of F)))_*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj
          (L((x)^*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj C)) ≅
      R((toSpecZ (Spec (.of F)))_*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
        (L((x)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
          (L(Mod.extendScalars (integersModPowReduction Y ℓ E n)).obj C)) :=
  haveI := isIso_derivedLowerStarIntegersModPowReduction ℓ E n (toSpecZ (Spec (.of F)))
  @asIso _ _ _ _ ((derivedLowerStarIntegersModPowReduction ℓ E n (toSpecZ (Spec (.of F)))).app
      (L((x)^*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj C))
    (NatIso.isIso_app_of_isIso
      (derivedLowerStarIntegersModPowReduction ℓ E n (toSpecZ (Spec (.of F)))) _) ≪≫
    R((toSpecZ (Spec (.of F)))_*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
      ((integersModPowReductionUpperStarIso ℓ E n x).app C)

/-- Reduction modulo `ℓⁿ` commutes with the sections of the stalk of the nearby cycles. -/
def arithmeticNearbyStalkSectionsReductionIso (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    L(Mod.extendScalars (integersModPowReduction specZ ℓ E n)).obj
        (arithmeticNearbyStalkSections (Profinite.padicIntegersRingObj ℓ E) B x) ≅
      arithmeticNearbyStalkSections (Profinite.integersModPowRingObj ℓ E n)
        (L(Mod.extendScalars (integersModPowReduction X ℓ E n)).obj B) x :=
  haveI := (nearbyCyclesReduction ℓ E k (endRing k) ι X f).1 n B
  pointSectionsReductionIso ℓ E n x
      (chartNearbyCycles (Profinite.padicIntegersRingObj ℓ E) ι f B) ≪≫
    R((toSpecZ (Spec (.of F)))_*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
      (L((x)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
        (asIso (nearbyCyclesCoefficientMap (ι := ι)
          (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f B)))

/-- Reduction modulo `ℓⁿ` commutes with the restriction to the special fibre of the pullback to
the strict chart: `(Li^* Lp^* B) ⊗^L 𝒪/ℓⁿ ≅ Li^* Lp^* (B ⊗^L 𝒪/ℓⁿ)`. -/
def specialPullbackReductionIso (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))) :
    L(Mod.extendScalars (integersModPowReduction (strictChartSpecial ι f) ℓ E n)).obj
        (L(((traitNearbyModel ι f).i)^*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj
          (strictChartPullback (Profinite.padicIntegersRingObj ℓ E) ι f B)) ≅
      L(((traitNearbyModel ι f).i)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
        (strictChartPullback (Profinite.integersModPowRingObj ℓ E n) ι f
          (L(Mod.extendScalars (integersModPowReduction X ℓ E n)).obj B)) :=
  (integersModPowReductionUpperStarIso ℓ E n (traitNearbyModel ι f).i).app _ ≪≫
    L(((traitNearbyModel ι f).i)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
      ((integersModPowReductionUpperStarIso ℓ E n (strictChartProjection ι f)).app B)

/-- Reduction modulo `ℓⁿ` commutes with the sections of the stalk of the restriction
`Li^* Lp^* B` of a complex to the special fibre. -/
def specialPointSectionsReductionIso (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    L(Mod.extendScalars (integersModPowReduction specZ ℓ E n)).obj
        (R((toSpecZ (Spec (.of F)))_*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj
          (L((x)^*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj
            (L(((traitNearbyModel ι f).i)^*⟦Profinite.padicIntegersRingObj ℓ E⟧).obj
              (strictChartPullback (Profinite.padicIntegersRingObj ℓ E) ι f B)))) ≅
      R((toSpecZ (Spec (.of F)))_*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
        (L((x)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
          (L(((traitNearbyModel ι f).i)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).obj
            (strictChartPullback (Profinite.integersModPowRingObj ℓ E n) ι f
              (L(Mod.extendScalars (integersModPowReduction X ℓ E n)).obj B)))) :=
  pointSectionsReductionIso ℓ E n x _ ≪≫
    R((toSpecZ (Spec (.of F)))_*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
      (L((x)^*⟦Profinite.integersModPowRingObj ℓ E n⟧).mapIso
        (specialPullbackReductionIso f ι ℓ E n B))

/-- Finite generation of the integral stalk cohomology of the nearby cycles from the finiteness
of the stalk cohomology of the reductions. -/
theorem moduleFinite_nearbyStalkCohomology_of_finite
    (ι : endRing k →+* endStrictRing k)
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (hfin : ∀ (m : ℕ) (j : ℤ), Finite (nearbyStalkCohomology
      (Profinite.integersModPowRingObj ℓ E.1 (m + 1)) f
        (L(Mod.extendScalars (integersModPowReduction X ℓ E.1 (m + 1))).obj B) x j))
    (n : ℤ) :
    Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))
      (nearbyStalkCohomology (Profinite.padicIntegersRingObj ℓ E.1) f B x n) :=
  derivedCompleteSectionsFinite ℓ E specZ _ (derivedCompleteIntegers_arithmeticNearbyStalkSections f ι ℓ E B hB x)
    (fun m j => Finite.of_equiv _ (((DerivedCategory.homologyFunctor _ j).mapIso
      ((condensedRingCoefficientSections _ specZ).rightDerivedFunctor.mapIso
        (arithmeticNearbyStalkSectionsReductionIso f ι ℓ E.1 (m + 1) B x))).toLinearEquiv.toEquiv.symm))
    n

theorem isUnit_ringChar_integersModPow [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ringChar k ≠ ℓ)
    (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ) :
    IsUnit (ringChar k : PadicAlgCl.integersModPow ℓ E n) := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have hcop : (ringChar k).Coprime (ℓ ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_primes hp (Fact.out)).2 hℓ)
  have h := ((ZMod.unitOfCoprime _ hcop).isUnit).map
    (ZMod.castHom (dvd_refl (ℓ ^ n)) (PadicAlgCl.integersModPow ℓ E n))
  rwa [ZMod.coe_unitOfCoprime, map_natCast] at h

omit [LocallyOfFiniteType f] [QuasiCompact f] in
/-- The stalk cohomology of the restriction `Li^* Lp^* B` of a complex to the special fibre is
finite in degree `n + 1` when that of the vanishing cycles is finite in degree `n` and that of the
nearby cycles in degree `n + 1`, by the vanishing-cycles triangle. -/
theorem finite_pointStalkCohomology_specialPullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (ι : endRing k →+* endStrictRing k)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (hΦ : Finite (pointStalkCohomology Λ f (vanishingCycles Λ (ι := ι) f B) x n))
    (hΨ : Finite (nearbyStalkCohomology Λ (ι := ι) f B x (n + 1))) :
    Finite (pointStalkCohomology Λ f
      (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) x (n + 1)) := by
  have h₁ := L((x)^*⟦Λ⟧).map_distinguished _
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f (strictChartPullback Λ ι f B)))
  have h₂ := R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map_distinguished _ h₁
  exact finite_homology_rightDerivedFunctor_obj₁_of_distTriang
    (condensedRingCoefficientSections Λ specZ) _ h₂ n (n + 1) rfl hΦ hΨ

/-- Finite generation of the integral stalk cohomology of the nearby cycles at the lift of a
rational point, from the finite-level statement. -/
theorem moduleFinite_nearbyStalkCohomology_integral
    (hF : FiniteNearbyVanishingStalkActionStatement.{u}) [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ringChar k ≠ ℓ) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B)
    (hBc : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) B)
    (n : ℤ) :
    Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))
      (nearbyStalkCohomology (Profinite.padicIntegersRingObj ℓ E.1) (ι := endStrictRingHom k) f B
        (rationalStrictChartPoint (f := f) x₀ hx₀) n) :=
  haveI : TopologicalSpace.NoetherianSpace X :=
    @IsNoetherian.noetherianSpace X (isNoetherian_of_endRing_chart f)
  moduleFinite_nearbyStalkCohomology_of_finite f (endStrictRingHom k) ℓ E B hB _
    (fun m j => ((hF k X f).1 (PadicAlgCl.integersModPow ℓ E.1 (m + 1))
      (isUnit_ringChar_integersModPow ℓ hℓ E.1 (m + 1)) _
      (boundedConstructible_derivedExtendScalars_integersModPowReduction X ℓ E.1 (m + 1) B hBc)
      x₀ hx₀ j).1) n

/-- The derived reduction modulo `ℓⁿ` of complexes on `Y` maps distinguished triangles to
distinguished triangles. -/
theorem integersModPowReduction_map_distinguished (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] (n : ℕ) (Y : Scheme.{u})
    (T : Pretriangulated.Triangle (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y))))
    (hT : T ∈ distTriang _) :
    letI := proEtSheafSymmetricCategory Y
    (L(Mod.extendScalars (integersModPowReduction Y ℓ E n))).mapTriangle.obj T ∈ distTriang _ :=
  letI := proEtSheafSymmetricCategory Y
  L(Mod.extendScalars (integersModPowReduction Y ℓ E n)).map_distinguished T hT

/-- Finite generation of the integral stalk cohomology of the vanishing cycles at the lift of a
rational point, from the finite-level statement. -/
theorem moduleFinite_vanishingStalkCohomology_integral
    (hF : FiniteNearbyVanishingStalkActionStatement.{u}) [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ringChar k ≠ ℓ) (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hB : derivedCompleteIntegers ℓ E.1 X B)
    (hBc : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) B)
    (n : ℤ) :
    Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))
      (pointStalkCohomology (Profinite.padicIntegersRingObj ℓ E.1) f
        (vanishingCycles (Profinite.padicIntegersRingObj ℓ E.1) (ι := endStrictRingHom k) f B)
        (rationalStrictChartPoint (f := f) x₀ hx₀) n) := by
  have : TopologicalSpace.NoetherianSpace X :=
    @IsNoetherian.noetherianSpace X (isNoetherian_of_endRing_chart f)
  obtain ⟨S, -, hS⟩ := (hF k X f).2
  refine derivedCompleteSectionsFinite ℓ E specZ _ (derivedCompleteIntegers_vanishingStalkSections f _ ℓ E B hB _)
    (fun m j => ?_) n
  have hunit := isUnit_ringChar_integersModPow ℓ hℓ E.1 (m + 1)
  have hbc := boundedConstructible_derivedExtendScalars_integersModPowReduction X ℓ E.1 (m + 1)
    B hBc
  have h₁ := L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧
    ).map_distinguished _ (chosenCoconeTriangle_distinguished
      (chartSpecialization (Profinite.padicIntegersRingObj ℓ E.1) f
        (strictChartPullback (Profinite.padicIntegersRingObj ℓ E.1) (endStrictRingHom k) f B)))
  have h₂ := R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧
    ).map_distinguished _ h₁
  have h₃ := integersModPowReduction_map_distinguished ℓ E.1 (m + 1) specZ _ h₂
  refine finite_homology_rightDerivedFunctor_obj₃_of_distTriang
    (condensedRingCoefficientSections (Profinite.integersModPowRingObj ℓ E.1 (m + 1)) specZ) _ h₃
    j (j + 1) rfl ?_ ?_
  · exact @Finite.of_equiv _ _
      ((hF k X f).1 (PadicAlgCl.integersModPow ℓ E.1 (m + 1)) hunit _ hbc x₀ hx₀ j).1
      ((DerivedCategory.homologyFunctor _ j).mapIso
        ((condensedRingCoefficientSections _ specZ).rightDerivedFunctor.mapIso
          (arithmeticNearbyStalkSectionsReductionIso f (endStrictRingHom k) ℓ E.1 (m + 1) B
            (rationalStrictChartPoint (f := f) x₀ hx₀)))).toLinearEquiv.toEquiv.symm
  · exact @Finite.of_equiv _ _ (finite_pointStalkCohomology_specialPullback f
        (Profinite.integersModPowRingObj ℓ E.1 (m + 1)) (endStrictRingHom k)
        (L(Mod.extendScalars (integersModPowReduction X ℓ E.1 (m + 1))).obj B)
        (rationalStrictChartPoint (f := f) x₀ hx₀) j
        (hS (PadicAlgCl.integersModPow ℓ E.1 (m + 1)) hunit _ hbc x₀ hx₀ j).1
        ((hF k X f).1 (PadicAlgCl.integersModPow ℓ E.1 (m + 1)) hunit _ hbc x₀ hx₀ (j + 1)).1)
      ((DerivedCategory.homologyFunctor _ (j + 1)).mapIso
        ((condensedRingCoefficientSections _ specZ).rightDerivedFunctor.mapIso
          (specialPointSectionsReductionIso f (endStrictRingHom k) ℓ E.1 (m + 1) B
            (rationalStrictChartPoint (f := f) x₀ hx₀)))).toLinearEquiv.toEquiv.symm

omit [Field k] in
/-- The finite-level stalk assertion implies finite generation of the integral stalks. -/
theorem integralNearbyVanishingStalkReduction : IntegralNearbyVanishingStalkReductionStatement.{u} := by
  intro hF k _ _ X f _ _ ℓ _ hℓ x₀ hx₀ L B hB hBc n
  exact ⟨moduleFinite_nearbyStalkCohomology_integral f hF ℓ hℓ x₀ hx₀ L B hB hBc n,
    moduleFinite_vanishingStalkCohomology_integral f hF ℓ hℓ x₀ hx₀ L B hB hBc n⟩

end Langlands.Henniart.Laumon
