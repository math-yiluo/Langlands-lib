import Langlands.Geometry.Building.KPTorusBuildingProof
import Langlands.Geometry.Building.DepthZero.Definitions
import Langlands.BruhatTits.IntegralModels.UnramifiedNormOneModel
import Langlands.BruhatTits.IntegralModels.PositivePointsComparison

/-!
# The finite reductive quotient of an unramified norm-one torus

For the norm-one torus `T = R¹_{E/F} G_m` of an unramified quadratic extension `E/F` and KP
building data of `T` satisfying the one-group axioms with `T(F)^0 = T(F)`, the finite group of
residue-field points of the reductive quotient at every facet has `q + 1` elements.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.Geometry.Building.KPBuildingDatum

open BruhatTits.IntegralModels

/-- For the norm-one torus of an unramified quadratic extension and data satisfying the
one-group axioms with `T(F)^0 = T(F)`, the finite group of residue-field points of the reductive
quotient at every facet has `q + 1` elements. -/
theorem card_finiteReductiveQuotientGroup_of_unramifiedNormOne
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E]
    (h2 : Module.finrank F E = 2) (hE : LocalGalois.Separable.ArithmeticUnramified F E)
    (D : KPBuildingDatum (WeilGm.normOne (CommRingCat.of F) E)) (hD : D.SatisfiesGroupAxioms)
    (hT0 : D.base.centralizerZero.map (rationalPoints.map D.base.centralizer.j) = ⊤)
    (x : BuildingFacet D.base.toValuationBuildingData) :
    Nat.card (D.finiteReductiveQuotientGroup x hD) = Nat.card 𝓀[F] + 1 := by
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hT := WeilGm.normOne_isTorus_of_finite_separable F E
  have : IsCommMonObj (WeilGm.normOne (CommRingCat.of F) E).X := hT.isCommMonObj
  have : IsAffine (WeilGm.normOne (CommRingCat.of F) E).X.left :=
    isAffine_of_isAffineHom (WeilGm.normOne (CommRingCat.of F) E).X.hom
  obtain ⟨D', Q', hQ', hD', hcard⟩ := UnramifiedNormOne.exists_quotientData F E h2 hE
  have hQ := hD.reductiveQuotients.facets.reductive_quotients x
  change Nat.card (rationalPoints (D.quotients.quotient x).quotient) = _
  rw [← hcard]
  refine SpecialFibreQuotientData.card_quotientPoints_eq_of_forall_isPGroup _ Q' hQ hQ' ?_
    (fun H hH => SpecialFibreQuotientData.eq_bot_of_isPGroup_of_isCommMonObj _ hQ H hH)
    (fun H hH => SpecialFibreQuotientData.eq_bot_of_isPGroup_of_isCommMonObj Q' hQ' H hH)
  rw [hD']
  exact (D.parahoric_eq_of_isTorus hT hD x).trans hT0

end Langlands.Geometry.Building.KPBuildingDatum
