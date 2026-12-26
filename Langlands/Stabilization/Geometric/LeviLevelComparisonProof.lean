import Langlands.Stabilization.Geometric.LeviLevelComparison
import Langlands.Stabilization.Geometric.LeviLevelTransferProof
import Langlands.Stabilization.Geometric.LeviLevelRowsProof
import Langlands.Stabilization.Geometric.GeometricLeviExpansionProof

/-! # Comparing the orbital and elliptic forms at two levels

This module proves `LeviLevelComparisonStatement`, the two identities of forms on pp. 138–141
of J. Arthur, *A stable trace formula I. General expansions* (2002), §10. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

/-- For a quasi-split group with the elliptic inputs at `S`, the ordinary inner sum `row` of a
Levi basis vector equals its endoscopic counterpart `leviEndoscopicCoefficient`. -/
private theorem quasi_row (Y : A.Enlargement S) (h : A.G.toMultipleGroup.IsQuasiSplit)
    (he : Y.C.EllipticInputs) (rM : A.Z.unramifiedClasses A.V S → ℂ) (e : A.D.Γ) :
    Y.row rM e = Y.I.leviEndoscopicCoefficient Y.C rM e := by
  have hc := coefficientRecursion Y.C
  have eq (x : Y.D.Γ) : Y.C.aEndEll x = Y.C.aEll x :=
    congrArg (fun a => a x.2) (hc.2.2.2.2.1 h .elliptic x.1).1
  rw [row, GlobalCentralTorus.UnramifiedProduct.Indexed.leviEndoscopicCoefficient,
    finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun k => ?_
  by_cases hz : Y.C.aEll (Y.I.product e k) = 0
  · simp [Set.indicator, eq, hz]
  have hx := (he.1 _ hz).1
  have ha : k ∈ Y.P.ellipticClasses := by
    refine ⟨e, Y.I.product e k, ?_, hx⟩
    simp [Y.I.pair_eq]
  have hb : k ∈ Y.I.endoscopicEllipticClasses Y.C := ⟨e, hc.2.2.2.2.2.1 hx⟩
  rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, eq]

/-- Equation (10.12) on the matched auxiliary tests of `LevelTransfers`: the auxiliary pairing
from the second part of the premise feeds the third part of `LevelFormsStatement`. -/
private theorem LevelTransfers.subtract (H : EndoscopicLevelFormsStatement.{u,v,w,r})
    {Y : A.Enlargement S} {u : Y.P.tests} {f : A.T.space} (B : Y.LevelTransfers u f) :
    Y.endoscopicGap u f - (if h : A.G.toMultipleGroup.IsQuasiSplit then Y.stableGap u h f else 0) =
      ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * B.gap e := by
  have hpair := H.2 Y u B.enlarged B.matchesS f B.g B.gS B.σ B.Q B.matchS B.σ.injective
    B.weight B.unit B.products B.outside
  exact ((H.1 Y u).2 B.original B.enlarged).2 B.matchesV B.matchesS f B.g B.gS
    B.σ _ B.matchV B.matchS hpair

end CoefficientCase.Enlargement

namespace OrbitalLevis.Level.GapData

variable {L : OrbitalLevis A} {X : L.Level S} {W : L.WeylOrders}
    {t : ∀ j, (L.levi j).M.T.space} {f : A.T.space} {sM : ∀ j, (X.sub j).I.Stable → ℂ}
    (B : X.GapData.{u,v,w,r,s} W t f sM)

/-- The rows of the endoscopic sum at the proper Levi `j`. -/
private def rowsAt (j : L.Index) := (X.sub j).levelRows (B.unram j) (X.r j) (t j)

/-- The stable local values at the proper Levi `j`. -/
private def stableAt (j : L.Index) : ∀ d, (B.rowsAt j).Index d → ℂ :=
  (X.sub j).levelStable (B.unram j) (X.r j) (t j) (sM j)

/-- The input of `LeviComparisonFormula` assembled from the geometric data, with the local
formula and vanishing from the first part of `leviLevelTransfer`. -/
private theorem compare : Nonempty (LeviComparison.{u,r,s} A.G
    (fun e => (A.C.proper.aux e).weight) B.transfers.gap W.ratio B.rowsAt B.stableAt) := by
  have h := (leviLevelTransfer.{u,v,w,r} B.system).1 B.C B.products
  exact ⟨⟨B.D, B.C, B.smaller, B.expansion, B.support, B.pairs, h.1, h.2, B.classes,
    B.labels, B.ratio, B.rows, B.stable⟩⟩

include B in
/-- The endoscopic identity when the ambient group and all proper Levis are quasi-split. -/
private theorem quasi_gap (H : EndoscopicLevelFormsStatement.{u,v,w,r})
    (h : A.G.toMultipleGroup.IsQuasiSplit) (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit) :
    X.full.endoscopicGap X.unit f = X.endoscopicProper W t := by
  rw [(H.1 X.full X.unit).1 h, B.invariant h]
  unfold invariantProper endoscopicProper
  refine finsum_congr fun j => congrArg (W.ratio j * ·) (finsum_congr fun e => ?_)
  rw [(X.sub j).quasi_row (hM j) (B.localData j).elliptic]

end OrbitalLevis.Level.GapData

/-- The two identities of forms on pp. 138–141 of STF I, with finite support of the summands
at each proper Levi. -/
theorem leviLevelComparison : LeviLevelComparisonStatement.{u,v,w,r,s} := by
  rintro H F _ _ _ A S L X W t f sM hM ⟨B⟩
  let := A.C.proper.reps.finite
  have hrows (j) := leviLevelRows (X.sub j) (B.unram j) (X.r j) (t j)
    ((leviLevelTransfer B.system).2 _ _ _ _ (B.localData j))
  obtain ⟨hstable, hdiff⟩ := geometricLeviExpansion.{u,v,w,r,s}.1
    (fun e => (A.C.proper.aux e).weight) B.transfers.gap W.ratio B.rowsAt B.stableAt
    B.compare (fun j => (hrows j).1)
  have he : (∑ᶠ j, W.ratio j * (B.rowsAt j).sum) = X.endoscopicProper W t :=
    finsum_congr fun j => congrArg (W.ratio j * ·) (hrows j).2.2.1
  rw [← B.transfers.subtract H, he] at hdiff
  refine ⟨fun j => (hrows j).2.1, ?_, ?_⟩
  · by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · exact B.quasi_gap H h (hM h)
    · simpa only [dite_eq_right h, ite_eq_right h, sub_zero] using hdiff
  · intro h
    have hs (j) := (hrows j).2.2.2 (hM h j) (sM j) (B.large h j) (hstable h j)
    refine ⟨fun j => (hs j).1, ?_⟩
    rw [dite_eq_left h, ite_eq_left h, B.quasi_gap H h (hM h)] at hdiff
    have heq := congrArg (X.endoscopicProper W t - ·) hdiff
    simp only [sub_sub_cancel] at heq
    exact heq.trans
      (finsum_congr fun j => congrArg (W.ratio j * ·) (hs j).2)

end Langlands.Stabilization.Geometric
