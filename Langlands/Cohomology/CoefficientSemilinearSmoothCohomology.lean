import Langlands.Sheaf.Equivariant.CoefficientSemilinearInverseImage
import Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement
import Langlands.Geometry.Analytic.SemilinearCompactLiftComparison

/-! # Smooth cohomology of étale sheaves after scalar extension with a coefficient action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)
open Langlands.Sheaf.Equivariant

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "ρ" => ((coefficientSemilinearExtension e hc G φ hφ).obj X).obj.ρAut
local notation "Jt" => varyingFieldTwistedQuasiEtaleTopology ρ
local notation "Lift" => semilinearCompactLiftSystem ρ
local notation "J₀" => fixedFieldHausdorffTopology etale X

include hE in
/-- The compact-probe lift system of the scalar extension has finite
equivariant refinements once compact Hausdorff quasi-étale tests carry local
lifts of the coefficient action, unique up to restriction, and compatible along
arrows. The space is Hausdorff and the action continuous by construction of
`coefficientSemilinearGSpaceFunctor`. -/
theorem coefficientCompactLiftSystem_hasFiniteEquivariantRefinements
    (hLift : SemilinearCompactQuasiEtaleActionLiftStatement ρ)
    (hComp : SemilinearCompactQuasiEtaleLiftCompatibilityStatement ρ) :
    (Lift).HasFiniteEquivariantRefinements Jt :=
  semilinearCompactLiftSystem_hasFiniteEquivariantRefinements ρ hE hLift hComp
    ((coefficientSemilinearExtension e hc G φ hφ).obj X).property.1
    ((coefficientSemilinearExtension e hc G φ hφ).obj X).property.2

variable [refinements : (semilinearCompactLiftSystem
  ((coefficientSemilinearExtension e hc G φ hφ).obj X).obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology
      ((coefficientSemilinearExtension e hc G φ hφ).obj X).obj.ρAut)]
include refinements

/-- The smooth sheaf of an étale sheaf on `X`: the discrete part of its inverse
image to the twisted compact-probe quasi-étale site of the scalar extension,
for the coefficient action of `G`. -/
def coefficientSmoothInverseImage : Sheaf J₀ M ⥤ SemilinearQuasiEtaleGSheaf ρ M :=
  coefficientCompactProbeInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⋙
    discreteCoreflector (R := R) Lift Jt

/-- The `q`-th smooth cohomology of an étale sheaf on `X` after scalar
extension along `e`: the right derived smooth global sections of its smooth
sheaf, a smooth representation of `G`. -/
def coefficientSmoothCohomology (q : ℕ) :
    Sheaf J₀ M ⥤ SmoothRep.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G :=
  coefficientSmoothInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⋙
    Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.smoothCohomology.{u, v, z, w}
      ρ R (refinements := refinements) q

/-- The canonical comparison from smooth cohomology, viewed as a
representation, to the cohomology representation of the ordinary restriction
of the smooth sheaf; the underlying module of the target is ordinary
compact-probe quasi-étale cohomology of the scalar extension. -/
def coefficientSmoothCohomologyComparison (q : ℕ) :
    coefficientSmoothCohomology.{u, v, z, w} e hc G φ hφ hE X R q ⋙ SmoothRep.toRep ⟶
      coefficientSmoothInverseImage.{u, v, z, w} e hc G φ hφ hE X R ⋙
        Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.restrictedCohomologyRep.{
          u, v, z, w} ρ R q :=
  Functor.whiskerLeft (coefficientSmoothInverseImage.{u, v, z, w} e hc G φ hφ hE X R)
    (Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.globalRepComparison.{u, v, z, w}
      ρ R (refinements := refinements) q)

end Langlands.Analytic.SpaceOverField
