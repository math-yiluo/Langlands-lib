import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralSpecialVertexStatement
import Langlands.BruhatTits.SpecialCompact.JointBasisStatement
import Langlands.Representation.Plancherel.RenardUniformizerSection
import Mathlib.GroupTheory.DoubleCoset

/-! # Renard's joint special-compact and basis package at the standard integral GL compact -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.Plancherel.RenardCartan
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BruhatTits.SpecialCompact

/-- For every matrix size and local field, the standard integral subgroup gives
the special compact, Iwasawa and Cartan comparisons, and simultaneous Iwahori
basis at one special vertex of the actual diagonal apartment. Each standard Levi
uses the preimage of this same integral subgroup. -/
def GeneralLinearIntegralJointBasisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (N : ℕ),
    let G := GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)
    let K₀ := (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints
    let hG := GeneralLinear.isConnectedReductiveStatement F (Fin N)
    haveI := hG.isAffineHom
    ∃ B : KPBuildingAssignment.{u}, B.IsValid ∧
      let V := (B.datum F G hG).base
      V.S = splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N)) ∧
        HEq V.i (GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)) ∧
        ∃ x : V.Apartment, V.apartment.IsSpecialApartmentVertex x ∧
          V.apartment.specialCompactSubgroup x = K₀ ∧
          ∀ ν : cocharacterLattice V.S, IsGenericCocharacter V.i ν →
            SpecialCompactProperties F V.i ν K₀ ∧
            SpecialLeviInheritance F V.isMaximalSplitTorus ν V.apartment x ∧
            Iwasawa.ParabolicPointProductFamily V.i ν K₀ ∧
            SpecialCompactRenardComparison V.apartment x ν
              V.centralizer.j V.centralizer.s V.centralizer.bijective ∧
            Function.Bijective (fun a : C0Plus _ V.i (positiveRelativeRoots V.i ν) =>
              DoubleCoset.mk K₀ K₀ a.val) ∧
            (∀ J : Set (characterLattice V.S), J ⊆ simpleRelativeRoots V.i ν →
              haveI := (Standard.isClosedSubgroup_leviHom V.i ν J).isAffineHom
              let KJ := K₀.comap (rationalPoints.map (Standard.leviHom V.i ν J))
              let iJ := Standard.leviTorusHom V.i ν J
              Iwasawa.ParabolicPointProductFamily iJ ν KJ ∧
                Function.Bijective (fun a : C0Plus _ iJ (positiveRelativeRoots iJ ν) =>
                  DoubleCoset.mk KJ KJ a.val)) ∧
            SpecialCompactStandardLeviCompatibility V.apartment x ν
              V.centralizer.s V.centralizer.bijective V.centralizer.j ∧
            SimultaneousStandardBasisAt V.i ν K₀

end Langlands.BruhatTits.SpecialCompact
