import Langlands.MathlibBase
import Langlands.Cohomology.DivisibleSystem.SmoothRationalLimit
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralUpperShriekCompatibility
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.UpperShriekCompatibility
import WeilConjectures.TraceFormula.PointFiberFunctorIntegralPerfect
import WeilConjectures.CategoryTheory.DerivedCategory.Perfect.LocalRing

/-!
# Rationalization of condensed integral compactly supported cohomology

The compactly supported direct image of a condensed integral complex
rationalizes to the compactly supported direct image of its rationalization.
Over a separably closed point the integral sections admit a bounded finite
free representative, whose termwise scalar extension represents rational sections.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open PadicAlgCl
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

/-- Derived coefficient change on bounded constructible complexes from `𝒪_E` to `ℚ̄_ℓ`,
through the finite subextension `E`. -/
abbrev integralConstructibleToPadicAlgCl (X : Scheme.{u}) :=
  boundedConstructibleExtendScalars X ℓ E ⋙ constructibleToPadicAlgCl X ℓ E

section Compactification

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 5000000 in
/-- Rationalization commutes with the compactly supported direct image attached to a
compactification. -/
def compactSupportIntegralRationalizationIso {f : X ⟶ Y} (c : Compactification f.left) :
    PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.1 c ⋙
        integralConstructibleToPadicAlgCl ℓ E Y.left ≅
      integralConstructibleToPadicAlgCl ℓ E X.left ⋙
        boundedConstructibleLowerShriekOfCompactification ℓ c :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedConstructibleLowerShriekOfCompactificationExtendScalarsIso
      ℓ E c) (constructibleToPadicAlgCl Y.left ℓ E) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (boundedConstructibleExtendScalars X.left ℓ E)
      (boundedConstructibleLowerShriekOfCompactificationToPadicAlgClIso ℓ E c) ≪≫
    (Functor.associator _ _ _).symm

end Compactification

section Point

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] Langlands.Cohomology.DivisibleSystem.moduleExtendScalars_additive

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- The integral sections of a bounded constructible complex on a separably closed point
have a strictly bounded, termwise finite free representative. -/
theorem exists_integralPointFiberFreeModel
    (N : Dᵇc((point Ω).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧) :
    ∃ (P : CochainComplex (ModuleCat.{u + 1} (Shrink.{u + 1} (integers ℓ E.1))) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i, Module.Free (Shrink.{u + 1} (integers ℓ E.1)) (P.X i)) ∧
      (∀ i, Module.Finite (Shrink.{u + 1} (integers ℓ E.1)) (P.X i)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ (pointFiberFunctorIntegral ℓ Ω E).obj N) := by
  have : IsLocalRing (Shrink.{u + 1} (integers ℓ E.1)) :=
    (shrinkRingEquiv ℓ E.1).isLocalRing
  obtain ⟨P, a, b, ha, hb, hP, ⟨e⟩⟩ :=
    (isPerfect_pointFiberFunctorIntegral_obj ℓ Ω E N).exists_free
  exact ⟨P, a, b, ha, hb, (fun i ↦ (hP i).1), (fun i ↦ (hP i).2), ⟨e.symm⟩⟩

variable [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

set_option maxHeartbeats 5000000 in
/-- A cochain model for integral sections yields a rational point model by termwise
extension along the inclusion of `𝒪_E` in the lifted `ℚ̄_ℓ`. -/
def integralPointFiberRationalModelIso
    (N : Dᵇc((point Ω).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (P : CochainComplex (ModuleCat.{u + 1} (Shrink.{u + 1} (integers ℓ E.1))) ℤ)
    (e : DerivedCategory.Q.obj P ≅ (pointFiberFunctorIntegral ℓ Ω E).obj N) :
    (pointFiberFunctor ℓ Ω).obj ((integralConstructibleToPadicAlgCl ℓ E (point Ω).left).obj N) ≅
      (DerivedCategory.Q (C := ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl ℓ)))).obj
        (((ModuleCat.extendScalars.{u + 1, u + 1, u + 1} (integersToULift.{u} ℓ E.1)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) := by
  let g := integersToULift.{u} ℓ E.1
  let F := ModuleCat.extendScalars.{u + 1, u + 1, u + 1} g
  have hg : g.Flat := flat_integersToULift.{u} ℓ E.1
  have : F.Additive :=
    Langlands.Cohomology.DivisibleSystem.moduleExtendScalars_additive.{u + 1, u + 1, u + 1} g
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let G := ModuleCat.derivedExtendScalars.{u} g hg
  let eN : (pointFiberFunctor ℓ Ω).obj
      ((integralConstructibleToPadicAlgCl ℓ E (point Ω).left).obj N) ≅
      G.obj ((pointFiberFunctorIntegral ℓ Ω E).obj N) :=
    (pointFiberFunctorIntegralExtendScalarsIso ℓ Ω E).app N
  let eP : G.obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    F.mapDerivedCategoryFactors.app P
  exact eN ≪≫ G.mapIso e.symm ≪≫ eP

end Point

end Langlands.Henniart.Laumon
