import Langlands.Stabilization.Geometric.OrdinaryLeviExpansion
import Langlands.Stabilization.Geometric.SL2LeviExpansion

/-! # The ordinary trace step for split SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open SpecialLinear.BinaryUpper
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {A : CoefficientCase.{0,0,0,0} F}
    {L : OrbitalLevis A}

/-- The split rank-one presentation and the choice of proper Levi list
and Weyl action, before computing the proper endoscopic data of the Levi. -/
structure SL2Diagonal (X : GeometricLeviExpansion.{0,0,0,0,0} L) where
  j : L.Index
  unique : ∀ i, i = j
  component : (L.levi j).M.G.Index
  singleG : Subsingleton A.G.Index
  singleM : Subsingleton (L.levi j).M.G.Index
  ambient : (A.G.component ((L.levi j).embedding.index component)).G ≅
    SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  torus : ((L.levi j).M.G.component component).G ≅
    (Diagonalizable.groupScheme (CommRingCat.of F) DiagonalLattice).toGrp
  diagonal : (L.levi j).embedding.map component ≫ ambient.hom =
    torus.hom ≫ diagonalInclusion (CommRingCat.of F)
  trivialCenter : ∀ U : Over (Spec (CommRingCat.of F)), Subsingleton (U ⟶ A.Z.Z.toGrp.X)
  trivialCharacter : ∀ z, A.ζ.character z = 1
  action : ∀ [_inst : Finite (sl2DiagonalWeyl F)],
    X.weyl j = SplitIdentity.weyl (sl2DiagonalWeyl F)

/-- Complete the presentation with the consequences of the rank-one bound. -/
def SL2Diagonal.withFacts {X : GeometricLeviExpansion.{0,0,0,0,0} L} (P : SL2Diagonal X)
    (hq : A.G.toMultipleGroup.IsQuasiSplit)
    (hn : IsEmpty (L.levi P.j).M.C.proper.reps.Index) : SL2LeviData X :=
  ⟨P.j, P.unique, P.component, P.singleG, P.singleM, P.ambient, P.torus, P.diagonal,
    P.trivialCenter, P.trivialCharacter, hq, hn, P.action⟩

/-- The proper term in the ordinary recursion at split SL₂. The smaller
stable sums have empty Levi lists, so the identity contributions agree. -/
def OrdinarySL2Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ {U : A.Solution} (D : U.Levels) (i : ↥A.settings)
      (X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i)) (P : SL2Diagonal X)
      (B : U.AuxiliaryTraces i) (I : i.val.T.space →ₗ[ℂ] ℂ),
      B.Stable → D.TraceInputs i X B I →
      (∀ e, IsEmpty (D.L ((A.system U.a).next i e)).Index) ∧
      ∃ (hq : i.val.G.toMultipleGroup.IsQuasiSplit)
        (hn : IsEmpty ((D.L i).levi P.j).M.C.proper.reps.Index),
        let E := P.withFacts hq hn
        Nat.card (sl2DiagonalWeyl F) = 2 ∧ X.ratio P.j = 1 / 2 ∧
        ∃! T, B.Step I T ∧ D.TraceExpansions i X B I T ∧
          ∀ f, T.difference f = 0 ∧ E.orbital f = E.transferred f ∧ E.transferred f = E.stable f ∧
            T.endoscopicDifference f = (1 / 2) * E.stable f ∧
            T.residualDifference hq f = (1 / 2) * E.stable f ∧
            ∃ _inst : Finite (sl2DiagonalWeyl F),
              let Y := SplitIdentity.pair (sl2DiagonalWeyl F)
              Nat.card Y.Left = 1 ∧ Nat.card Y.Right = 1 ∧
              Y.groupCoefficient = 1 ∧ Y.leviCoefficient = 1 ∧ Y.extensionCoefficient = 1 ∧
              (∑ᶠ _ : Y.Left, Y.leftWeight * E.stable f) = T.residualDifference hq f ∧
              (∑ᶠ _ : Y.Right, Y.rightWeight * E.stable f) - T.residualDifference hq f = 0

end Langlands.Stabilization.Geometric
