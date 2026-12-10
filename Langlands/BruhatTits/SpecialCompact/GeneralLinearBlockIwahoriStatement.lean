import Langlands.BruhatTits.SpecialCompact.CongruenceBasis.LinearSetting
import Langlands.Group.GL.BlockIwahoriBasisStatement
import Langlands.Representation.Conductor.PrincipalCongruence

/-! # The general congruence factorization in block matrix coordinates -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.BruhatTits.SpecialCompact.CongruenceGL

namespace Langlands.BruhatTits.SpecialCompact

/-- In the identity representation of `GL_N`, the general linear congruence
factorization has the concrete principal-level block factors. -/
def GeneralLinearPrincipalBlockComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] (n : ℕ)
    (B : GeneralLinear.BlockShape (n + 1)) (a : ℕ), 0 < a →
    let R := (ValuativeRel.valuation F).integer
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (n + 1)) (CommRingCat.of F)
    let χ := GroupScheme.GeneralLinear.blockShapeCocharacter B (CommRingCat.of F)
    let J := linearCongruence (𝟙 G) R.subtype (IsLocalRing.maximalIdeal R ^ a)
    let K := Conductor.principalLevelSubgroup F n a
    let e := GroupScheme.GeneralLinear.rationalPointsEquiv (n + 1) (CommRingCat.of F)
    ∀ g ∈ J, ∃ l m v : rationalPoints G,
      l ∈ J ⊓ (Dynamic.unipotent (Dynamic.oppositeCocharacter χ)).carrier (Over.mk (𝟙 _)) ∧
      m ∈ J ⊓ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) ∧
      v ∈ J ⊓ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) ∧ g = l * m * v ∧
      e l ∈ B.iwahoriLower F K ∧ e m ∈ B.iwahoriLevi F K ∧ e v ∈ B.iwahoriUpper F K

/-- The principal-level comparison gives the concrete cofinal block Iwahori
basis, with both weak-chamber containments in the supplied topology. -/
def GeneralLinearBlockIwahoriRecoveryStatement : Prop :=
  GeneralLinearPrincipalBlockComparisonStatement.{u} ∧
    ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (N : ℕ)
      (B : GeneralLinear.BlockShape N) (T : F.TopologicalData),
      B.BlockIwahoriBasisStatement T

end Langlands.BruhatTits.SpecialCompact
