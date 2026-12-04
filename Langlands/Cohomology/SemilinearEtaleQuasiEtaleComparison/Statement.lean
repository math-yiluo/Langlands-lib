import Langlands.Cohomology.SemilinearEtaleGlobalComparison.Statement
import Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement
import Langlands.Sheaf.Equivariant.SemilinearEquivariantEtaleToCompactProbe

/-! # Semilinear étale and quasi-étale cohomological change of site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Cohomology.SemilinearEtaleQuasiEtaleComparison

variable {G : Type z} [Group G] [TopologicalSpace G]
  (X : SemilinearGSpace.{u, v} G) (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "Je" => semilinearEquivariantEtaleTopology X
local notation "Jq" => semilinearEquivariantQuasiEtaleTopology X
local notation "ρX" => X.obj.ρAut

private def etaleBase : SemilinearEquivariantEtaleSite X :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by
    let F : SemilinearGSpace.{u, v} G ⥤ _ := SemilinearGSpace.forget
    change varyingFieldEtale (F.map (𝟙 X))
    rw [F.map_id]
    exact varyingFieldEtale.id_mem _)

/-- Cohomology on the equivariant étale site over the identity test. -/
def equivariantEtaleCohomology (q : ℕ) : Sheaf Je M ⥤ M :=
  haveI := semilinearEquivariantSite_hasSheafify.{u, v, z, w} X R varyingFieldEtale Je
  haveI := semilinearEquivariantSite_enoughInjectives.{u, v, z, w} X R varyingFieldEtale Je
  (sheafSectionsModule Je R (etaleBase X)).rightDerived q

/-- Cohomology on the equivariant quasi-étale site over the identity test. -/
def equivariantQuasiEtaleCohomology (q : ℕ) : Sheaf Jq M ⥤ M :=
  haveI := semilinearEquivariantSite_hasSheafify.{u, v, z, w} X R varyingFieldQuasiEtale Jq
  haveI := semilinearEquivariantSite_enoughInjectives.{u, v, z, w} X R varyingFieldQuasiEtale Jq
  let U := (SemilinearEquivariantEtaleSite.toQuasiEtaleSite X).obj (etaleBase X)
  (sheafSectionsModule Jq R U).rightDerived q

/-- Theorem 1.6.1(iii), invariant cohomology under semilinear change of site. -/
def EquivariantSemilinearEtaleQuasiEtaleCohomologyStatement [IsTopologicalGroup G] : Prop :=
  OpenQuotientsSmall.{max u v, z} (G := G) →
    ∀ q : ℕ, Nonempty
      (equivariantEtaleCohomology.{u, v, z, w} X R q ≅
        semilinearEquivariantEtaleToCompactProbeInverseImage.{u, v, z, w} X R ⋙
          equivariantQuasiEtaleCohomology.{u, v, z, w} X R q)

/-- The twisted change of site restricts to smooth semilinear module
sheaves by the definition of étale smoothness. -/
def smoothEtaleToCompactProbe :
    SemilinearEtaleGSheaf.{u, v, z, w} ρX R ⥤ SemilinearQuasiEtaleGSheaf ρX M :=
  ObjectProperty.lift _
    (semilinearEtaleGSheafInclusion.{u, v, z, w} ρX R ⋙
      semilinearEtaleToCompactProbeInverseImage.{u, v, z, w} ρX R)
    fun F => F.property

variable [IsTopologicalGroup G]
  [refinements : (semilinearCompactLiftSystem X.obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology X.obj.ρAut)]
  (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X.obj.V)
  (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} X.obj.ρAut R)
  [EnoughInjectives (SemilinearEtaleGSheaf.{u, v, z, w} X.obj.ρAut R)]

/-- Theorem 1.6.1(iii), comparison in smooth representations under the
actual étale to quasi-étale inverse image. -/
def SmoothSemilinearEtaleQuasiEtaleCohomologyStatement : Prop :=
  let _ : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements
    (twistedTopology ρX (varyingFieldQuasiEtaleTopology X.obj.V)) := refinements
  OpenQuotientsSmall.{max u v, z} (G := G) →
    ∀ q : ℕ, Nonempty
      (SemilinearEtaleGlobalComparison.smoothCohomology.{u, v, z, w} X R hμ h q ≅
        smoothEtaleToCompactProbe.{u, v, z, w} X R ⋙
          SemilinearQuasiEtaleGlobalComparison.smoothCohomology.{u, v, z, w} ρX R q)

end Langlands.Cohomology.SemilinearEtaleQuasiEtaleComparison
