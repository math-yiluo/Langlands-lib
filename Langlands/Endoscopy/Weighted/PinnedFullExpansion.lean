import Langlands.Endoscopy.Weighted.PinnedKostantFaces
import Langlands.Endoscopy.Weighted.PinnedFullProduct
import Langlands.Endoscopy.Weighted.LiftCenterTransport
import Langlands.Endoscopy.Weighted.LaurentInputs

/-! # Full matching and stable subtraction on a regular row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open CentralProjection ValuativeRel RationalLie Nonstandard SimultaneousTransfer
open scoped NNReal
open private model_charP from Langlands.Endoscopy.Weighted.RegularCoverProof

universe v e a b d s t u z k r
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {n : P.Y}

namespace AuxiliaryArgument

/-- The height and the translated row are in the original normalization.
The identity lift and the proper lifts are specified in group coordinates. -/
structure FullLift (A : AuxiliaryArgument.{e,a,b,d,t} P j n)
    (C : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))) where
  c : (P.aux n).C
  height : A.rows.height.UnitFiber j.val c
  Q : InducedRegular.{a,b,d,0,e,0} U.F
  q : Q.L.rows.regular
  coeff : (⟨(P.aux n).aux, (P.aux n).ordinary, A.rows.translatedRow A.index c⟩ :
      Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
    ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩
  twists : FullTwists.{v,e,a,b,d,s} Q q
  geometry : twists.Hyperspecial C
  groupRow : TrivialLiftRow P.tower n Q.D
  centers : Q.D.CenterTransport C.X.twisted

namespace FullLift
variable {A : AuxiliaryArgument.{e,a,b,d,t} P j n}
  {C : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))}
  (L : FullLift.{v,e,a,b,d,s,t,u,z,k} A C)

def row : TrivialLiftRow P.tower n C.X.twisted := L.centers.row L.groupRow

theorem raw : P.raw j n = (L.twists.factor : ℂ) * C.ordinary := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  have hq := L.Q.comparison unitEvaluation.2.2 movingOrder
  have hd : (P.aux n).DisjointCells {L.c} := by
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  rw [InducedRegular.raw_average hp j n, centralSum _ _ _ hd _ L.height.resolves,
    Finset.sum_singleton, ← L.geometry.transferred]
  exact (A.rows.liftAt A.index L.c hq L.coeff).eval hq

end FullLift
end AuxiliaryArgument

/-- The full group and its induced rows, with center maps, hyperspecial
calibrations and local products at the repeated lifts. -/
structure FullExpansion (U : ModelField E) [CharZero U.F]
    (P : InducedRegular.{a,b,d,0,e,0} U.F) (j : P.L.rows.regular) where
  main : CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))
  twists : FullTwists.{v,e,a,b,d,s} P j
  geometry : twists.Hyperspecial main
  centers : P.D.CenterTransport main.X.twisted
  node : P.Y → CompactLieData.{0,u,e,z,0,0,e,e,k} U (ringChar (LocalField.ResidueField U.F))
  argument : ∀ n, AuxiliaryArgument.{e,a,b,d,t} P j n
  lift : ∀ n, AuxiliaryArgument.FullLift.{v,e,a,b,d,s,t,u,z,k} (argument n) (node n)
  positive : ∀ n, twists.W.positive = (lift n).twists.W.positive
  root : ∀ q, twists.ProductLink (lift (P.root q)).twists main (node (P.root q))
    (centers.lifts q) ((lift (P.root q)).row.lifts none)
  proper : ∀ n s, (lift n).twists.ProductLink (lift (P.tower.child n s)).twists
    (node n) (node (P.tower.child n s))
    ((lift n).row.lifts (some s)) ((lift (P.tower.child n s)).row.lifts none)

namespace FullExpansion
variable (D : FullExpansion.{v,e,a,b,d,s,t,u,z,k} U P j)

def Standard : Prop := D.main.standard ∧ ∀ n, (D.node n).standard

def Paired : Prop := D.main.nonstandard ∧ ∀ n, (D.node n).nonstandard

/-- The identification of the stable terms uses only the equations at
the induced arguments. -/
theorem stable (hs : ∀ n, (D.node n).standard) (hn : ∀ n, (D.node n).nonstandard)
    (q : P.D.inducedElliptic) :
    P.tower.stable (P.raw j) (P.root q) =
      (D.main.withVolume D.twists.factor).value (D.centers.lifts q) := by
  let _ := model_charP U
  have hp := CharP.char_is_prime (LocalField.ResidueField U.F) (ringChar (LocalField.ResidueField U.F))
  let V := fun n => (D.node n).withVolume (D.lift n).twists.factor
  have h := (stableLiftDescent P.tower (P.raw j)).2
    (fun n => (D.node n).X.twisted) (fun n => (D.lift n).row) V
    (fun n s => ((D.proper n s).haar ((D.positive n).symm.trans (D.positive _))).value_eq
      (D.lift n).twists.factor_pos (D.lift _).twists.factor_pos)
    (fun n => by
      rw [(D.lift n).raw, (V n).sum_eq]
      exact (D.node n).withVolume_descent hp (hs n) (hn n) _)
  exact (h _).trans (((D.root q).haar (D.positive _)).value_eq D.twists.factor_pos
    (D.lift _).twists.factor_pos).symm

/-- Direct reduction using the two Lie equations, before changing fields. -/
theorem identity (hs : D.Standard) (hn : D.Paired) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := model_charP U
  have hp := CharP.char_is_prime (LocalField.ResidueField U.F) (ringChar (LocalField.ResidueField U.F))
  rw [D.geometry.transferred, D.main.withVolume_descent hp hs.1 hn.1]
  unfold RegularSummands.endoscopic endoscopicRegularSum
  apply Fintype.sum_equiv D.centers.lifts
  intro q
  rw [D.centers.coefficient, P.stable, D.stable hs.2 hn.2]

/-- The arithmetic conditions for specializing the two sources are
separate from the group and stable subtraction hypotheses. -/
structure Models (N : ℕ) where
  main : CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} D.main N
  node : ∀ n, CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} (D.node n) N

namespace Models
variable {D} {N : ℕ} (M : D.Models.{v,e,a,b,d,s,t,u,z,k,r} N)
  (h2 : 2 < ringChar (LocalField.ResidueField U.F))
  (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
  (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
  (hs : StandardLaurentInput.{r} (LocalField.ResidueField U.F) N)
  (hn : PairedLaurentInput.{r} (LocalField.ResidueField U.F) N)

include M h2 hg H hs hn

theorem specialize : D.Standard ∧ D.Paired := by
  have main := M.main.specialize h2 hg H (M.main.standard_of_laurent hs)
    (M.main.paired_of_laurent hn)
  have node (n : P.Y) := (M.node n).specialize h2 hg H
    ((M.node n).standard_of_laurent hs) ((M.node n).paired_of_laurent hn)
  exact ⟨⟨main.1, fun n => (node n).1⟩, ⟨main.2, fun n => (node n).2⟩⟩

theorem identity : (P.sums j).endoscopic = (P.sums j).transferred := by
  obtain ⟨h, h'⟩ := M.specialize h2 hg H hs hn
  exact D.identity h h'

end Models
end FullExpansion
end Langlands.Endoscopy.Weighted.Unramified
