import Langlands.Endoscopy.Weighted.EpsilonHaarLink
import Langlands.Endoscopy.Weighted.PinnedStandardFamily
import Langlands.Endoscopy.Weighted.RegularCoverProof

/-! # Pinned descent with a separate Haar comparison on each lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection ValuativeRel RationalLie Nonstandard
open scoped NNReal

universe v e a b d s u l z a' b' i' j' k t r

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : Unramified.InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}

theorem CompactLieData.withVolume_descent
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p] (hp : p.Prime)
    (A : CompactLieData.{0,u,l,z,a',b',i',j',k} U p) (hs : A.standard)
    (hn : A.nonstandard) (m : ℝ≥0) :
    (m : ℂ) * A.ordinary = endoscopicRegularSum A.X.twisted (A.withVolume m).value := by
  rw [compactLieDescent U p hp A hs hn]
  unfold endoscopicRegularSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [A.withVolume_value, mul_left_comm]

namespace Unramified

namespace PinnedStandardFamily
variable {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}
  (A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C)

/-- Mean of the reciprocal compact masses over surviving twists. -/
def volumeFactor : ℝ≥0 := (A.n : ℝ≥0)⁻¹ * ∑ y, (A.ratio y)⁻¹

theorem volumeFactor_pos : 0 < A.volumeFactor := by
  have h : 0 < (A.n : ℝ≥0) := by exact_mod_cast A.S.pos
  exact mul_pos (inv_pos.mpr h) (Finset.sum_pos (fun y _ => inv_pos.mpr (A.ratio_pos y))
    ⟨⟨0, A.S.pos⟩, Finset.mem_univ _⟩)

theorem coe_volumeFactor : (A.volumeFactor : ℂ) = A.coefficient := by
  simp [volumeFactor, coefficient]

end PinnedStandardFamily

/-- The descent diagram for a regular argument with its chosen auxiliary
translates. At a repeated lift, match the Lie classes after accounting
for the two covering volumes. -/
structure PinnedHaarExpansion (U : ModelField E) [CharZero U.F] (p : ℕ)
    (P : InducedRegular.{a,b,d,0,e,0} U.F) (j : P.L.rows.regular) where
  main : CompactLieData.{0,u,l,z,a',b',i',j',k} U p
  lifts : P.D.inducedElliptic ≃ main.X.twisted.inducedElliptic
  levi : P.D.leviIndex = main.X.twisted.leviIndex
  ambient : ∀ q, P.D.ambientIndex q = main.X.twisted.ambientIndex (lifts q)
  node : P.Y → CompactLieData.{0,u,l,z,a',b',i',j',k} U p
  row : ∀ n, TrivialLiftRow P.tower n (node n).X.twisted
  family : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j main
  argument : ∀ n, AuxiliaryArgument.{e,a,b,d,t} P j n
  lift : ∀ n, AuxiliaryArgument.StandardLift.{v,e,a,b,d,s,u,l,z,a',b',i',j',k,t}
    (argument n) (node n)
  root : ∀ q, main.HaarLink (node (P.root q)) (lifts q) ((row (P.root q)).lifts none)
    family.volumeFactor (lift (P.root q)).family.volumeFactor
  proper : ∀ n s, (node n).HaarLink (node (P.tower.child n s))
    ((row n).lifts (some s)) ((row (P.tower.child n s)).lifts none)
    (lift n).family.volumeFactor (lift (P.tower.child n s)).family.volumeFactor

namespace PinnedHaarExpansion
variable (B : PinnedHaarExpansion.{v,e,a,b,d,s,u,l,z,a',b',i',j',k,t} U p P j)

theorem coefficient (q : P.D.inducedElliptic) :
    P.D.coefficient q = B.main.X.twisted.coefficient (B.lifts q) := by
  rw [EndoscopicLifts.coefficient, EndoscopicLifts.coefficient, B.levi, B.ambient]

section
variable [CharP (IsLocalRing.ResidueField (valuation E).integer) p]
  (hp : p.Prime) (hs : ∀ n, (B.node n).standard) (hn : ∀ n, (B.node n).nonstandard)

include hp hs hn

theorem stable (q : P.D.inducedElliptic) :
    P.tower.stable (P.raw j) (P.root q) =
      (B.main.withVolume B.family.volumeFactor).value (B.lifts q) := by
  let V := fun n => (B.node n).withVolume (B.lift n).family.volumeFactor
  have h := (stableLiftDescent P.tower (P.raw j)).2
    (fun n => (B.node n).X.twisted) B.row V
    (fun n s => (B.proper n s).value_eq (B.lift n).family.volumeFactor_pos
      (B.lift _).family.volumeFactor_pos)
    (fun n => by
      rw [(B.lift n).raw, ← (B.lift n).family.coe_volumeFactor, (V n).sum_eq]
      exact (B.node n).withVolume_descent hp (hs n) (hn n) _)
  exact (h _).trans ((B.root q).value_eq B.family.volumeFactor_pos
    (B.lift _).family.volumeFactor_pos).symm

theorem identity (h₁ : B.main.standard) (h₂ : B.main.nonstandard) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  rw [B.family.transferred, ← B.family.coe_volumeFactor, B.main.withVolume_descent hp h₁ h₂]
  unfold RegularSummands.endoscopic endoscopicRegularSum
  apply Fintype.sum_equiv B.lifts
  intro q
  rw [B.coefficient, P.stable, B.stable hp hs hn]

end

open private model_charP from Langlands.Endoscopy.Weighted.RegularCoverProof

/-- Specialization at the residue characteristic, using local Lie models
at the main datum and at every node of the group recursion. -/
theorem local_identity
    (D : PinnedHaarExpansion.{v,e,a,b,d,s,u,e,z,0,0,e,e,k,t} U
      (ringChar (LocalField.ResidueField U.F)) P j) {N : ℕ}
    (M : CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} D.main N)
    (A : ∀ n, CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} (D.node n) N)
    (h2 : 2 < ringChar (LocalField.ResidueField U.F))
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : M.StandardSource ∧ ∀ n, (A n).StandardSource)
    (hn : M.PairedSource ∧ ∀ n, (A n).PairedSource) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := model_charP U
  have hm := M.specialize h2 hg H hs.1 hn.1
  have ha n := (A n).specialize h2 hg H (hs.2 n) (hn.2 n)
  exact D.identity hg.1 (fun n => (ha n).1) (fun n => (ha n).2) hm.1 hm.2

end PinnedHaarExpansion
end Unramified
end Langlands.Endoscopy.Weighted
