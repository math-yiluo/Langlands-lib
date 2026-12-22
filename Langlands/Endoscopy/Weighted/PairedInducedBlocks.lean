import Langlands.Endoscopy.Weighted.PairedLargePeeling
import Langlands.Endoscopy.Weighted.InducedBlocks
import Langlands.Endoscopy.Weighted.PairedSourceModelsProof
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof

/-! # Splitting measured blocks on the full paired interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard CentralProjection RootInduction

universe z u x y v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} (M : LeviPair ρ) {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  {Place : Type z} (P : PlacePartition Place)

/-- Relative spaces, and hence every ordinary coefficient, agree after
reindexing the second interval. -/
theorem d_iso (e : V ≃ₗ[ℝ] RealCocharacters A) (L U W : hd.cut.Interval) :
    (hd.cut.spaces e).d L U W =
      ((cut₂ M hd.cut).spaces (e.trans (realPush ψ))).d
        (iso M hd.cut L) (iso M hd.cut U) (iso M hd.cut W) := by
  simp only [LeviSpaces.d, LeviSpaces.relative,
    flat₂ M hd e, OrderIso.map_bot]
  have iff : ((iso M hd.cut U) ≤ (iso M hd.cut L) ∧ (iso M hd.cut W) ≤ (iso M hd.cut L)) ↔
      U ≤ L ∧ W ≤ L := and_congr (iso M hd.cut).le_iff_le (iso M hd.cut).le_iff_le
  by_cases h : U ≤ L ∧ W ≤ L
  · rw [ite_eq_left h, ite_eq_left (iff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt iff.mp h)]

/-- The measured families on the two intervals, with their own face restrictions.
The second family still uses its native Levi indices. -/
structure Blocks (M : LeviPair ρ) (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e) where
  left : InducedBlockFamily.{u,x,y} hd.cut (trivial M.levi₁) e
  right : InducedBlockFamily.{u,x,y} (cut₂ M hd.cut) (trivial M.levi₂) (e.trans (realPush ψ))
  left_compatible : left.Compatible he
  right_compatible : right.Compatible ((invariantFrame_realPush_iff ρ e).mp he)

namespace Blocks
variable {M hd he} (T : Blocks.{u,x,y} M hd he)

theorem first_ordinary :
    ((interval M hd).centers₁ (splitting M hd he).first (splitting M hd he).complements).rows.Ordinary
      P (T.left.values P) :=
  T.left.ordinary he P (hd.cut.centers hd (hd.chamber M.levi₁) he) T.left_compatible

theorem second_ordinary :
    ((interval M hd).centers₂ (splitting M hd he).second LinearIsometry.id
      (splitting M hd he).identity (splitting M hd he).complements).rows.Ordinary P
      (T.right.values P) := by
  intro L R hr
  have he' := (invariantFrame_realPush_iff ρ e).mp he
  have hd' := hd.paired M
  have h := T.right.ordinary he' P
    ((cut₂ M hd.cut).centers hd' (hd'.chamber M.levi₂) he') T.right_compatible
  refine (h (iso M hd.cut L) R hr).trans (Eq.symm ?_)
  refine Fintype.sum_equiv (iso M hd.cut).toEquiv _ _ fun U => ?_
  refine Fintype.sum_equiv (iso M hd.cut).toEquiv _ _ fun W => ?_
  change ((hd.cut.spaces e).d L U W : ℂ) * _ * _ = _
  rw [d_iso M hd e]
  rfl

/-- The auxiliary integral for the base Levi, with no stable subtraction. -/
def bottom : ℂ :=
  let C := hd.cut.cuts (trivial M.levi₁)
  (T.left.row ⊥ (C.face ⊥).roots (C.admits_roots ⊥)).remove.value ⊤

theorem stable_bottom :
    (interval M hd).cuts₁.stable (T.left.values P) P.remove ⊥ = T.bottom := by
  let C := hd.cut.cuts (trivial M.levi₁)
  let R := (C.face ⊥).roots
  let D := rootTower ρ.first M.first
  have : IsEmpty (D.proper R) := by
    refine ⟨fun q => (D.decrease R q).not_ge ?_⟩
    change R.val.ncard ≤ (D.child R q).val.ncard
    exact Set.ncard_le_ncard (show R.val ⊆ (D.child R q).val from (D.child R q).property)
  change D.stable (T.left.values P P.remove) R = _
  rw [D.stable_leaf, T.left.values_at he P (C.admits_roots ⊥), InducedBlocks.value_remove]
  rfl

/-- On the common interval only the two stable comparisons and the nonzero
bottom value are needed in addition to the individual block restrictions. -/
theorem peels
    (hw : (interval M hd).Matches (T.left.values P) (T.right.values P) P.whole)
    (hr : (interval M hd).Matches (T.left.values P) (T.right.values P) P.remove)
    (hn : T.bottom ≠ 0) :
    (splitting M hd he).Peels.{z}
      (fun i => T.left.values P P.keep i.val) (fun i => T.right.values P P.keep i.val) :=
  ⟨Place, P, T.left.values P, T.right.values P, T.first_ordinary P, T.second_ordinary P,
    hw, hr, (T.stable_bottom P).trans_ne hn, fun _ => rfl, fun _ => rfl⟩

end Blocks
end Langlands.Endoscopy.Weighted.PairedCut
