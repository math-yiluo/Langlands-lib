import Langlands.Endoscopy.Weighted.PinnedStandardFamily
import Langlands.Endoscopy.Weighted.RegularDescentProof

/-! # Stable subtraction with the covering volumes at the auxiliary nodes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open CentralProjection ValuativeRel

theorem StableTower.stable_sub {α : Type*} (D : StableTower α) (J K : α → ℂ) (i : α) :
    D.stable (fun n => J n - K n) i = D.stable J i - D.stable K i := by
  induction i using (measure D.dim).wf.induction with
  | h i ih =>
    rw [D.stable_eq, D.stable_eq J i, D.stable_eq K i]
    have hs : (∑ s, (D.index i s : ℂ)⁻¹ * D.stable (fun n => J n - K n) (D.child i s)) =
        (∑ s, (D.index i s : ℂ)⁻¹ * D.stable J (D.child i s)) -
        ∑ s, (D.index i s : ℂ)⁻¹ * D.stable K (D.child i s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [ih _ (D.decrease i s), mul_sub]
    rw [hs]
    abel

namespace Unramified.CompactRegular

universe v e a b d s u l z a' b' i' j' k' t
variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  {C : CompactRegular.{0,u,l,z,a',b',i',j',k',a,b,d,e,0} U p P}

/-- Standard geometric comparisons for the main datum and the auxiliary
translates, indexed by the same compact Lie descent diagram. -/
structure PinnedExpansion (C : CompactRegular.{0,u,l,z,a',b',i',j',k',a,b,d,e,0} U p P)
    (j : P.L.rows.regular) where
  main : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k'} P j C.main
  argument : ∀ n, AuxiliaryArgument.{e,a,b,d,t} P j n
  lift : ∀ n, AuxiliaryArgument.StandardLift.{v,e,a,b,d,s,u,l,z,a',b',i',j',k',t}
    (argument n) (C.node n)

namespace PinnedExpansion
variable (B : PinnedExpansion.{v,e,a,b,d,s,u,l,z,a',b',i',j',k',t} C j)

/-- The difference of the two mean reciprocal volumes at a node,
weighted by the standard ordinary Lie sum there. -/
def correction (n : P.Y) : ℂ :=
  ((B.lift n).family.coefficient - B.main.coefficient) * (C.node n).ordinary

theorem stable_correction (n : P.Y) :
    P.tower.stable B.correction n = P.tower.stable (P.raw j) n -
      B.main.coefficient * P.tower.stable (fun r => (C.node r).ordinary) n := by
  have h : B.correction = fun r =>
      P.raw j r - B.main.coefficient * (C.node r).ordinary := by
    funext r
    rw [correction, (B.lift r).raw, sub_mul]
  rw [h, P.tower.stable_sub]
  exact congrArg (P.tower.stable (P.raw j) n - ·) (P.tower.stable_scale (fun _ => rfl) n)

variable [CharP (IsLocalRing.ResidueField (valuation E).integer) p]
  (hp : p.Prime) (hs : C.standard) (hn : C.nonstandard)

include hp hs hn

/-- Both Lie inputs are used on the standard rows, before inserting
the volume factors from the group side. -/
theorem standard_stable (q : P.D.inducedElliptic) :
    P.tower.stable (fun n => (C.node n).ordinary) (P.root q) =
      C.main.innerValues.value (C.lifts q) := by
  have lie := compactLieDescent.{0,u,l,z,a',b',i',j',k'} U p hp
  have h := (stableLiftDescent P.tower (fun n => (C.node n).ordinary)).2
    (fun n => (C.node n).X.twisted) C.row (fun n => (C.node n).innerValues)
    (fun n r => (C.proper n r).value_eq)
    (fun n => (lie (C.node n) (hs.2 n) (hn.2 n)).trans (C.node n).innerValues.sum_eq.symm)
  exact (h _).trans (C.root q).value_eq.symm

/-- Exact comparison for possibly different covering normalizations.
All surviving twists, component indices and auxiliary character
averages are included in the two group sums. -/
theorem difference :
    (P.sums j).endoscopic - (P.sums j).transferred =
      endoscopicRegularSum P.D (fun q => P.tower.stable B.correction (P.root q)) := by
  have h : C.main.ordinary = endoscopicRegularSum P.D
      (fun q => P.tower.stable (fun n => (C.node n).ordinary) (P.root q)) := by
    rw [compactLieDescent U p hp C.main hs.1 hn.1]
    symm
    apply Fintype.sum_equiv C.lifts
    intro q
    dsimp only
    rw [C.coefficient, standard_stable hp hs hn]
  rw [B.main.transferred, h]
  unfold RegularSummands.endoscopic endoscopicRegularSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [P.stable, B.stable_correction, mul_sub, mul_left_comm B.main.coefficient]

include B in
theorem identity (h : ∀ n, (B.lift n).family.coefficient = B.main.coefficient) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  apply sub_eq_zero.mp
  rw [B.difference hp hs hn]
  have hz (n) : B.correction n = 0 := by rw [correction, h n, sub_self, zero_mul]
  exact Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _
    (P.tower.stable_zero B.correction hz _)

include B in
/-- In particular a single common index ratio suffices, independently
of the numbers of twists or rational representatives at each node. -/
theorem identity_of_constant (r : NNReal) (hm : ∀ y, B.main.ratio y = r)
    (ha : ∀ n y, (B.lift n).family.ratio y = r) :
    (P.sums j).endoscopic = (P.sums j).transferred :=
  B.identity hp hs hn fun n =>
    ((B.lift n).family.coefficient_of_constant r (ha n)).trans
      (B.main.coefficient_of_constant r hm).symm

end PinnedExpansion
end Unramified.CompactRegular
end Langlands.Endoscopy.Weighted
