import Langlands.Geometry.LambdaAdicRealization
import WeilConjectures.AlgebraicGeometry.RegularExtensionComparison
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients

/-!
# Constructibility from local freeness of the integral limit

If the integral limit is locally finite free, its derived rationalization is
the rationalized module placed in degree zero.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections

noncomputable local instance (priority := 30000) ambientDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) {X : Scheme.{u}}

private theorem isLocallyFree_rationalization
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X)}
    (hM : ProEtale.IsLocallyFree (integralRing P X) M) :
    ProEtale.IsLocallyFree (rationalRing ℓ X)
      ((Mod.extendScalars (rationalizationMap P X)).obj M) := by
  obtain ⟨𝒰, h𝒰⟩ := (ProEtale.isLocallyFree_iff M).mp hM
  refine (ProEtale.isLocallyFree_iff _).mpr ⟨𝒰, fun i ↦ ?_⟩
  let a := rationalizationMap P (𝒰.X i)
  exact ((h𝒰 i).map (Mod.extendScalars a) (Mod.regularExtensionIso a)).of_iso
    ((pullIso P.condensedMap (𝒰.f i)).app M)

/-- Derived rationalization of a locally free integral limit agrees with ordinary
rationalization placed in degree zero. -/
noncomputable def ambientRealizationIsoOfIntegralLocallyFree (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪)
    (hM : ProEtale.IsLocallyFree (integralRing P X) ((integralLimit P X).obj S)) :
    (ambientRealization P X).obj S ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((Mod.extendScalars (rationalizationMap P X)).obj ((integralLimit P X).obj S)) :=
  (Mod.extendScalars (rationalizationMap P X)).leftDerivedFunctorSingleFunctorIsoOfFlat hM.flat

/-- Local freeness of the integral limit implies bounded constructibility of the ambient
rational realization. -/
theorem ambientBounded_of_integralLocallyFree (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪)
    (hM : ProEtale.IsLocallyFree (integralRing P X) ((integralLimit P X).obj S)) :
    ProEtale.boundedConstructible (rationalRing ℓ X) ((ambientRealization P X).obj S) :=
  (ProEtale.boundedConstructible (rationalRing ℓ X)).prop_of_iso
    (ambientRealizationIsoOfIntegralLocallyFree P S hM).symm
    (boundedConstructible_singleFunctor_zero_obj _ _
      (isLocallyFree_rationalization P hM).isConstructibleModuleObject)

end Langlands.Geometry.LambdaAdicRealization
