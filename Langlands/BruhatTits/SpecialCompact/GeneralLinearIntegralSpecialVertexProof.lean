import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralSpecialVertexStatement
import Langlands.BruhatTits.SpecialCompact.ValidTorusRebasingProof
import Langlands.BruhatTits.SpecialCompact.LeviApartmentComparison
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourceCompactProof

/-! # The standard integral compact in a valid diagonal building assignment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BruhatTits.SpecialCompact

private theorem specialVertex_of_compatibleApartment {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (V : ValuationBuildingData G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hS : V.S = S) (hi : HEq V.i i)
    (C : CentralizerDatum i) (D : KPApartmentData i (localFieldOrder F))
    (hD : D.IsOmegaCompatible C) (x : D.Apartment) (hx : D.IsSpecialApartmentVertex x) :
    ∃ y : V.Apartment, V.apartment.IsSpecialApartmentVertex y ∧
      V.apartment.specialCompactSubgroup y = D.specialCompactSubgroup x := by
  obtain ⟨hG, T, j, hj, E, A, hE⟩ := V
  subst S
  obtain rfl := eq_of_heq hi
  have hDE : D = E := omegaCompatibleApartmentUniqueness F G hG T j hj A D E
    (hD.of_centralizerDatum A) hE
  subst D
  exact ⟨x, hx, rfl⟩

/-- The full building assignment may be chosen at the diagonal torus so that
the special compact is the standard integral subgroup of `GL_N`. -/
theorem generalLinearIntegralSpecialVertex : GeneralLinearIntegralSpecialVertexStatement.{u} := by
  intro F _ _ _ _ N
  dsimp only
  let G := GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N))
  let i := GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)
  let hG : IsConnectedReductive G := GeneralLinear.isConnectedReductiveStatement F (Fin N)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨_, hi, C, D, x, hD, _, hx, hK⟩ :=
    Langlands.HarishChandraSchwartz.generalLinearSourceCompactGeometry F N
  obtain ⟨B₀, hB₀⟩ := bruhatTitsAvailability.{u}
  obtain ⟨B, hB, hS, hiB⟩ := validAssignmentTorusRebasing B₀ hB₀ F G hG S i hi
  obtain ⟨y, hy, hyK⟩ := specialVertex_of_compatibleApartment
    (B.datum F G hG).base.toValuationBuildingData hS hiB C D hD.omegaCompatible x hx
  exact ⟨B, hB, hS, hiB, y, hy, hyK.trans hK⟩

end Langlands.BruhatTits.SpecialCompact
