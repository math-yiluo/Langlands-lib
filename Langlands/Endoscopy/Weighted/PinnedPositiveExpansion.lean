import Langlands.Endoscopy.Weighted.PinnedProductLink

/-! # Stable subtraction with the original connected centralizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open CentralProjection ValuativeRel RationalLie Nonstandard SimultaneousTransfer
open scoped NNReal
open private model_charP from Langlands.Endoscopy.Weighted.RegularCoverProof

universe v e a b d s t u z k r
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {N : ℕ}

namespace AuxiliaryArgument

/-- Choose the translate by height. Compare its coefficients in the
original ordinary distribution, prior to the stabilizer change. -/
structure PositiveLift {n : P.Y} (A : AuxiliaryArgument.{e,a,b,d,t} P j n)
    (C : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))) where
  c : (P.aux n).C
  height : A.rows.height.UnitFiber j.val c
  Q : InducedRegular.{a,b,d,0,e,0} U.F
  q : Q.L.rows.regular
  coeff : (⟨(P.aux n).aux, (P.aux n).ordinary, A.rows.translatedRow A.index c⟩ :
      Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
    ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩
  family : PinnedPositiveFamily.{v,e,a,b,d,s,u,e,z,0,0,e,e,k} Q q C

namespace PositiveLift
variable {n : P.Y} {A : AuxiliaryArgument.{e,a,b,d,t} P j n}
  {C : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))}
  (L : PositiveLift.{v,e,a,b,d,s,t,u,z,k} A C)

theorem raw : P.raw j n = (L.family.factor : ℂ) * C.ordinary := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  have hq := L.Q.comparison unitEvaluation.2.2 movingOrder
  have hd : (P.aux n).DisjointCells {L.c} := by
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  rw [InducedRegular.raw_average hp j n, centralSum _ _ _ hd _ L.height.resolves,
    Finset.sum_singleton, ← L.family.transferred]
  exact (A.rows.liftAt A.index L.c hq L.coeff).eval hq

end PositiveLift
end AuxiliaryArgument

/-- Local models for both Lie inputs and the product charts of the
repeated lifts. The measures have a common positive mass at the group
arguments. Their compact masses can vary. -/
structure PinnedPositiveExpansion (U : ModelField E) [CharZero U.F]
    (P : InducedRegular.{a,b,d,0,e,0} U.F) (j : P.L.rows.regular) (N : ℕ) where
  main : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))
  lifts : P.D.inducedElliptic ≃ main.X.twisted.inducedElliptic
  levi : P.D.leviIndex = main.X.twisted.leviIndex
  ambient : ∀ q, P.D.ambientIndex q = main.X.twisted.ambientIndex (lifts q)
  node : P.Y → CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))
  row : ∀ n, TrivialLiftRow P.tower n (node n).X.twisted
  family : PinnedPositiveFamily.{v,e,a,b,d,s,u,e,z,0,0,e,e,k} P j main
  argument : ∀ n, AuxiliaryArgument.{e,a,b,d,t} P j n
  lift : ∀ n, AuxiliaryArgument.PositiveLift.{v,e,a,b,d,s,t,u,z,k} (argument n) (node n)
  positive : ∀ n, family.W.positive = (lift n).family.W.positive
  root : ∀ q, family.ProductLink (lift (P.root q)).family
    (lifts q) ((row (P.root q)).lifts none)
  proper : ∀ n s, (lift n).family.ProductLink (lift (P.tower.child n s)).family
    ((row n).lifts (some s)) ((row (P.tower.child n s)).lifts none)
  model : CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} main N
  auxiliary : ∀ n, CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} (node n) N

namespace PinnedPositiveExpansion
variable (B : PinnedPositiveExpansion.{v,e,a,b,d,s,t,u,z,k,r} U P j N)

def StandardSource : Prop := B.model.StandardSource ∧ ∀ n, (B.auxiliary n).StandardSource

def PairedSource : Prop := B.model.PairedSource ∧ ∀ n, (B.auxiliary n).PairedSource

theorem coefficient (q : P.D.inducedElliptic) :
    P.D.coefficient q = B.main.X.twisted.coefficient (B.lifts q) := by
  rw [EndoscopicLifts.coefficient, EndoscopicLifts.coefficient, B.levi, B.ambient]

variable (h2 : 2 < ringChar (LocalField.ResidueField U.F))
  (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
  (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
  (hs : B.StandardSource) (hn : B.PairedSource)

include h2 hg H hs hn

theorem stable (q : P.D.inducedElliptic) :
    P.tower.stable (P.raw j) (P.root q) =
      (B.main.withVolume B.family.factor).value (B.lifts q) := by
  let _ := model_charP U
  let V := fun n => (B.node n).withVolume (B.lift n).family.factor
  have h := (stableLiftDescent P.tower (P.raw j)).2
    (fun n => (B.node n).X.twisted) B.row V
    (fun n s => ((B.proper n s).haar ((B.positive n).symm.trans (B.positive _))).value_eq
      (B.lift n).family.factor_pos (B.lift _).family.factor_pos)
    (fun n => by
      have hL := (B.auxiliary n).specialize h2 hg H (hs.2 n) (hn.2 n)
      rw [(B.lift n).raw, (V n).sum_eq]
      exact (B.node n).withVolume_descent hg.1 hL.1 hL.2 _)
  exact (h _).trans (((B.root q).haar (B.positive _)).value_eq B.family.factor_pos
    (B.lift _).family.factor_pos).symm

/-- The equality for the original group measures, before the singleton
changes of normalization in the pinned families. -/
theorem identity : (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := model_charP U
  have hL := B.model.specialize h2 hg H hs.1 hn.1
  rw [B.family.transferred, B.main.withVolume_descent hg.1 hL.1 hL.2]
  unfold RegularSummands.endoscopic endoscopicRegularSum
  apply Fintype.sum_equiv B.lifts
  intro q
  rw [B.coefficient, P.stable, B.stable h2 hg H hs hn]

end PinnedPositiveExpansion
end Langlands.Endoscopy.Weighted.Unramified
