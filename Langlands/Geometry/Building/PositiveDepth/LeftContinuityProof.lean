import Langlands.Geometry.Building.PositiveDepth.Statement
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadLeftContinuity

/-! # Left continuity of the Moy–Prasad lattices `𝔤_{x,r}`: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance leftContinuityBaseChangeAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- **Left continuity of the lattices `𝔤_{x,r}` (KP §13.3.1).** The smooth models `𝒢_{x,u}`
and `𝒢_{x,r}` have the same integral points over the integers of `K = F^ur` for `u` in an
interval `(s, r]`, so they have the same Lie lattice. -/
theorem moyPrasadLieLeftContinuity : MoyPrasadLieLeftContinuityStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r hr
  obtain ⟨s, hs, hsu⟩ :=
    P.unramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad_exists_left_const
      P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) hr
  refine ⟨s, hs, fun u h₁ h₂ => ?_⟩
  exact IntegralModel.lieLattice_eq_of_unramified (P.moyPrasadModel_isSmooth hG hP h x u)
    (P.moyPrasadModel_isSmooth hG hP h x r)
    (by rw [P.moyPrasadModel_unramifiedIntegralPoints, P.moyPrasadModel_unramifiedIntegralPoints,
      hsu u h₁ h₂])

end Langlands.Geometry.Building
