import Langlands.Sheaf.Equivariant.CompletedGaloisInverseImage
import Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement
import Langlands.Geometry.Analytic.SemilinearCompactLiftComparison

/-! # Smooth Galois cohomology of étale sheaves after completed scalar extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)
open Langlands.Sheaf.Equivariant

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable (p : ℕ) [Fact p.Prime] (F : Type u)
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory)
  (R : Type (max (u + 1) (v + 1) w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) w} R
local notation "Γ" => Field.absoluteGaloisGroup F
local notation "ρ" => ((completedGaloisSemilinearExtension p F).obj X).obj.ρAut
local notation "Jt" => varyingFieldTwistedQuasiEtaleTopology ρ
local notation "Lift" => semilinearCompactLiftSystem ρ
local notation "J₀" => fixedFieldHausdorffTopology etale X

include hE in
/-- The compact-probe lift system of the completed scalar extension has finite
equivariant refinements once compact Hausdorff quasi-étale tests carry local
lifts of the absolute Galois action, unique up to restriction, and compatible
along arrows. The space is Hausdorff and the action continuous by construction
of the completed scalar extension. -/
theorem completedGaloisCompactLiftSystem_hasFiniteEquivariantRefinements
    (hLift : SemilinearCompactQuasiEtaleActionLiftStatement ρ)
    (hComp : SemilinearCompactQuasiEtaleLiftCompatibilityStatement ρ) :
    (Lift).HasFiniteEquivariantRefinements Jt :=
  semilinearCompactLiftSystem_hasFiniteEquivariantRefinements ρ hE hLift hComp
    ((completedGaloisSemilinearExtension p F).obj X).property.1
    ((completedGaloisSemilinearExtension p F).obj X).property.2

variable [refinements : (semilinearCompactLiftSystem
  ((completedGaloisSemilinearExtension p F).obj X).obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology
      ((completedGaloisSemilinearExtension p F).obj X).obj.ρAut)]
include refinements

/-- The smooth sheaf of an étale sheaf on `X`: the discrete part of its inverse
image to the twisted compact-probe quasi-étale site of the completed scalar
extension, for the absolute Galois action. -/
def completedGaloisSmoothInverseImage : Sheaf J₀ M ⥤ SemilinearQuasiEtaleGSheaf ρ M :=
  completedGaloisCompactProbeInverseImage.{u, v, w} p F hE X R ⋙
    discreteCoreflector (R := R) Lift Jt

/-- The `q`-th smooth Galois cohomology of an étale sheaf on `X`: the right
derived smooth global sections of its smooth sheaf on the completed scalar
extension, a smooth representation of the absolute Galois group. -/
def completedGaloisSmoothCohomology (q : ℕ) :
    Sheaf J₀ M ⥤ SmoothRep.{max (u + 1) (v + 1) w, u, max (u + 1) (v + 1) w} R Γ :=
  completedGaloisSmoothInverseImage.{u, v, w} p F hE X R ⋙
    Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.smoothCohomology.{u, v, u, w}
      ρ R (refinements := refinements) q

/-- The canonical comparison from smooth Galois cohomology, viewed as a
representation, to the cohomology representation of the ordinary restriction
of the smooth sheaf; the underlying module of the target is ordinary
compact-probe quasi-étale cohomology of the completed scalar extension. -/
def completedGaloisSmoothCohomologyComparison (q : ℕ) :
    completedGaloisSmoothCohomology.{u, v, w} p F hE X R q ⋙ SmoothRep.toRep ⟶
      completedGaloisSmoothInverseImage.{u, v, w} p F hE X R ⋙
        Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.restrictedCohomologyRep.{
          u, v, u, w} ρ R q :=
  Functor.whiskerLeft (completedGaloisSmoothInverseImage.{u, v, w} p F hE X R)
    (Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.globalRepComparison.{u, v, u, w}
      ρ R (refinements := refinements) q)

end Langlands.Analytic.SpaceOverField
