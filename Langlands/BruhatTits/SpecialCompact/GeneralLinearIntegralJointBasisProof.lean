import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralJointBasisStatement
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralSpecialVertexProof
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralCartanProof
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralLeviCartanProof
import Langlands.BruhatTits.SpecialCompact.JointBasisFinalAssembly
import Langlands.BruhatTits.SpecialCompact.AvailableBasisProof

/-! # The joint compact and basis assertions at the standard integral GL compact -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.Plancherel.RenardCartan
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BruhatTits.SpecialCompact

private theorem integralCartan_of_diagonalTorus {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (N : ℕ)
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)}
    (hS : S = splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N)))
    (hi : HEq i (GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)))
    (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν) :
    let K₀ := (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints
    Function.Bijective (fun a : C0Plus _ i (positiveRelativeRoots i ν) =>
      DoubleCoset.mk K₀ K₀ a.val) ∧
    ∀ J ⊆ simpleRelativeRoots i ν,
      haveI := (Standard.isClosedSubgroup_leviHom i ν J).isAffineHom
      let KJ := K₀.comap (rationalPoints.map (Standard.leviHom i ν J))
      let iJ := Standard.leviTorusHom i ν J
      Function.Bijective (fun a : C0Plus _ iJ (positiveRelativeRoots iJ ν) =>
        DoubleCoset.mk KJ KJ a.val) := by
  subst S
  obtain rfl := eq_of_heq hi
  exact ⟨generalLinearIntegralCartan F N ν hν, generalLinearIntegralLeviCartan F N ν hν⟩

/-- The standard integral compact at the diagonal special vertex realizes
the joint compact and basis assertions of Renard V.5.1 and V.5.2. -/
theorem generalLinearIntegralJointBasis : GeneralLinearIntegralJointBasisStatement.{u} := by
  intro F _ _ _ _ N
  dsimp only
  let G := GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
  let hG := GeneralLinear.isConnectedReductiveStatement F (Fin N)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨B, hB, hS, hi, x, hx, hK⟩ := generalLinearIntegralSpecialVertex F N
  let V := (B.datum F G hG).base
  have hA : B.IsAvailableFor F G hG := hB.isAvailableFor
  refine ⟨B, hB, hS, hi, x, hx, hK, ?_⟩
  intro ν hν
  obtain ⟨hP, hLevi, hBasis⟩ := availableSimultaneousStandardBasis F G hG B hB ν hν x hx
  have hI := ((Iwasawa.availableIwasawa F G hG B hA ν hν).1 x hx).2.2.1
  obtain ⟨hCartan, hLeviCartan⟩ :=
    validSpecialCompactRenardCartanComparison F G hG B hB ν hν x hx
  obtain ⟨hIntegralCartan, hLeviIntegralCartan⟩ :=
    integralCartan_of_diagonalTorus N hS hi ν hν
  refine ⟨hK ▸ hP, hLevi, hK ▸ hI, hCartan, hIntegralCartan, ?_,
    hLeviCartan, hK ▸ hBasis⟩
  intro J hJ
  have : IsAffineHom (Standard.leviScheme V.i ν J).X.hom :=
    (Standard.isClosedSubgroup_leviHom V.i ν J).isAffineHom
  obtain ⟨hM, BM, hAM, hSM, hiM, xM, hxM, hKM⟩ :=
    availableSpecialLeviCompact F G hG B hB ν hν x hx J hJ
  have hMI := parabolicPointProductFamily_of_heq hSM hiM _
    (fun ν' hν' => ((Iwasawa.availableIwasawa F _ hM BM hAM ν' hν').1 xM hxM).2.2.1) ν
    (isGenericCocharacter_leviTorusHom hν J)
  rw [hKM, KPApartmentData.specialCompactLeviSubgroup, hK] at hMI
  exact ⟨hMI, hLeviIntegralCartan J hJ⟩

end Langlands.BruhatTits.SpecialCompact
