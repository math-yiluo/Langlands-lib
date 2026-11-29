import Langlands.Correspondence.Laumon.NearbySpecialization
import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.IntegralModelAmbient
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.LiftMorphisms
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushResidueFinal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsComp

/-!
# Coefficient changes for nearby cycles on the strict charts

For a chart `f : X ⟶ Spec A` with base map `ι` into the strict henselian ring, the nearby
cycles `Ψ(B) = Ψ_M(B^nr)` of an arithmetic input `B` are those of `traitNearbyModel ι f`
applied to the pullback `B^nr` along the strict-chart projection. For a coefficient change
`a : Λ ⟶ Λ'`, `nearbyCyclesCoefficientMap` is the comparison `T_a Ψ(B) ⟶ Ψ(T_a B)`, where `T_a`
is the derived extension of scalars along `a`.

The statements give integral models of finite diagrams of bounded constructible
`ℚ̄_ℓ`-complexes, the invertibility of the comparison for the reductions `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` and
`𝒪_E ⟶ 𝔽_E` and for the scalar extensions `𝒪_L ⟶ L ⟶ ℚ̄_ℓ`, and its compatibility with
morphisms of inputs, specialization, the arithmetic action and composite coefficient changes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

variable {k : Type u} [Field k]

section Defs

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The coefficient comparison for the nearby cycles of an arithmetic input on `X`. -/
def nearbyCyclesCoefficientMap
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).obj
        (chartNearbyCycles Λ ι f B) ⟶
      chartNearbyCycles Λ' ι f ((L(Mod.extendScalars (coefficientMap a X))).obj B) :=
  chartNearbyCyclesCoefficientMap f a (strictChartPullback Λ ι f B) ≫
    ((traitNearbyModel ι f).nearbyCycles Λ').map
      ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)

/-- The symmetric monoidal structure on pro-étale sheaves of abelian groups on `X` whose braiding
is `sheafBraidedCategory Ab X`; it is the symmetric structure `sheafSymmetricCategory X`, with its
braiding written as the braided structure for which `isCommMonObj_condensedRingObj` is stated. -/
abbrev proEtSheafSymmetricCategory (X : Scheme.{u}) :
    SymmetricCategory (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) where
  toBraidedCategory := sheafBraidedCategory Ab X
  symmetry := (sheafSymmetricCategory (A := Ab.{u + 1}) X).symmetry

/-- The transitivity isomorphism `T_c ≅ T_a ⋙ T_b` of the derived extensions of scalars on `X`
along coefficient changes with `a ≫ b = c` (`Mod.derivedExtendScalarsCompIso`). -/
def coefficientChangeCompIso {Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'']
    [IsCommMonObj Λ''] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c] (hc : a ≫ b = c)
    (Y : Scheme.{u}) :
    L(Mod.extendScalars (coefficientMap c Y)) ≅
      L(Mod.extendScalars (coefficientMap a Y)) ⋙ L(Mod.extendScalars (coefficientMap b Y)) :=
  letI := proEtSheafSymmetricCategory Y
  Mod.derivedExtendScalarsCompIso (coefficientMap a Y) (coefficientMap b Y)
    (coefficientMap c Y) (coefficientMap_comp_eq a b c hc Y)

end Defs

/-- Rationalization `𝒪_L → L → E` of an integral complex. -/
abbrev ladicRationalization (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicAlgCl.FiniteIntermediateField ℓ)
    (X : Scheme.{u}) :
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X)) ⥤
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :=
  L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ L) X)) ⋙
    L(Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) X))

/-- Compatible integral models of finite diagrams of bounded constructible `E`-complexes. -/
def NearbyCyclesIntegralModelStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [IsNoetherian X] [TopologicalSpace.NoetherianSpace X]
    (n m : ℕ) (K : Fin n → DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))),
    (∀ i, boundedConstructible _ (K i)) →
    ∀ (s t : Fin m → Fin n) (g : ∀ r, K (s r) ⟶ K (t r)),
    ∃ (L : PadicAlgCl.FiniteIntermediateField ℓ)
      (K₀ : Fin n → DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X)))
      (e : ∀ i, (ladicRationalization ℓ L X).obj (K₀ i) ≅ K i)
      (g₀ : ∀ r, K₀ (s r) ⟶ K₀ (t r)) (N : ℕ),
      (∀ i, derivedCompleteIntegers ℓ L X (K₀ i) ∧ boundedConstructible _ (K₀ i) ∧
        ∃ d : ℤ, (K₀ i).IsGE d) ∧
      ∀ r, (ladicRationalization ℓ L X).map (g₀ r) ≫ (e (t r)).hom =
        (e (s r)).hom ≫ (((ℓ : ℤ) ^ N) • g r)

/-- The coefficient comparison of nearby cycles is invertible for the reductions
`𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` at every level and every input, and for `𝒪_E ⟶ 𝔽_E` on bounded below inputs
when `E` is finite over `ℚ_ℓ`. Compatibility with specialization is the specialization conjunct of
`NearbyCyclesCoefficientNaturalityStatement`. -/
def NearbyCyclesReductionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
    (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    (∀ (n : ℕ) (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))),
      IsIso (nearbyCyclesCoefficientMap (ι := ι) (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f B)) ∧
    ∀ [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
      (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))) (d : ℤ), B.IsGE d →
      IsIso (nearbyCyclesCoefficientMap (ι := ι) (Profinite.padicIntegersRingObjToResidueField ℓ E) f B)

/-- `Ψ` commutes with the scalar extensions `𝒪_L → L` and `L → E` on bounded below complexes. -/
def NearbyCyclesRationalizationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicAlgCl.FiniteIntermediateField ℓ)
    (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    (∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X))) (d : ℤ), B.IsGE d →
      IsIso (nearbyCyclesCoefficientMap (ι := ι) (padicIntegersRingObjToContinuousMapRingObj ℓ L) f B)) ∧
    ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj L.1) X))) (d : ℤ), B.IsGE d →
      IsIso (nearbyCyclesCoefficientMap (ι := ι) (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) f B)

/-- The coefficient comparison is natural, carries specialization and the arithmetic action to
those of the new coefficients, and is transitive for composite coefficient changes. -/
def NearbyCyclesCoefficientNaturalityStatement : Prop :=
  ∀ (Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    (∀ (B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) (g : B ⟶ B'),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
          (((traitNearbyModel ι f).nearbyCycles Λ).map (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫
        nearbyCyclesCoefficientMap a f B' =
      nearbyCyclesCoefficientMap a f B ≫ ((traitNearbyModel ι f).nearbyCycles Λ').map
        (L((strictChartProjection ι f)^*⟦Λ'⟧).map ((L(Mod.extendScalars (coefficientMap a X))).map g))) ∧
    (∀ B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
          (nearbySpecialization Λ f B) ≫ nearbyCyclesCoefficientMap a f B =
        (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app
            (strictChartPullback Λ ι f B) ≫
          L(((traitNearbyModel ι f).i)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) ≫
          nearbySpecialization Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B)) ∧
    (∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp ι = ι),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
          (nearbyCyclesAction Λ f B σ hσ) ≫ nearbyCyclesCoefficientMap a f B =
        (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
            (chartNearbyCycles Λ ι f B) ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map (nearbyCyclesCoefficientMap a f B) ≫
          nearbyCyclesAction Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ) ∧
    ∀ (Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ''] [IsCommMonObj Λ'']
      (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c] (hc : a ≫ b = c)
      (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))),
      nearbyCyclesCoefficientMap c f B ≫ ((traitNearbyModel ι f).nearbyCycles Λ'').map
          (L((strictChartProjection ι f)^*⟦Λ''⟧).map
            ((coefficientChangeCompIso a b c hc X).hom.app B)) =
        (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
            (chartNearbyCycles Λ ι f B) ≫
          (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map
            (nearbyCyclesCoefficientMap a f B) ≫
          nearbyCyclesCoefficientMap b f ((L(Mod.extendScalars (coefficientMap a X))).obj B)

end Langlands.Henniart.Laumon
