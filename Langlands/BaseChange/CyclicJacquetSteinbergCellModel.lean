import Langlands.BaseChange.CyclicJacquetSteinbergPiece
import Langlands.BaseChange.CyclicJacquetTableCutIndices

/-!
# The Steinberg factor at a target table cell

The transported Steinberg action retains its source phase and has the
normalized cut exponent determined by the cell's column prefix.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open Unramified

universe u v

attribute [local irreducible] source target

section Transport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)

set_option maxHeartbeats 1500000 in
private theorem targetCellFactor_eq_cast (A : SourceFactors.{u, v} F T w)
    (q : (i : Fin C.length) × Fin (target w i).length)
    (s : (j : Fin B.length) × Fin (source w j).length)
    (hs : (B.flattenBlockEquiv (source w)).symm (targetGrouping w q) = s)
    (e : (source w s.1).size s.2 = (target w q.1).size q.2) :
    letI := T.topology
    targetCellFactor w F T (flattenedSourceFactor F T w A) q.1 q.2 =
      (e ▸ A s.1 s.2 : SmoothRep.{0, u, v} ℂ
        (GeneralLinear ((target w q.1).size q.2) F.Carrier)) := by
  subst s
  rfl

end Transport

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "SmoothAt" k =>
  SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier)

/-- The length `k` Steinberg cut after `b` entries of a row of length `n`,
with unramified phase `z`. -/
def phasedSteinbergCut (n b k : ℕ) (hk : 0 < k) (z : ℂˣ) :
    SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier) :=
  let A := cyclicSteinbergAtRank.{u, v} F k hk
  let s := cyclicSteinbergCutExponent n b k
  (A.twist ((T).determinantPowerCharacter k s) ((T).isOpen_ker_determinantPowerCharacter k s)).twist
    ((T).determinantUnramifiedCharacter k z) ((T).isOpen_ker_determinantUnramifiedCharacter k z)

private theorem phasedSteinbergCut_cast (n : ℕ) {b b' k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hb : b = b') (e : k = k') (z : ℂˣ) :
    cast (congrArg (fun t => SmoothAt t) e) (phasedSteinbergCut.{u, v} F n b k hk z) =
      phasedSteinbergCut.{u, v} F n b' k' hk' z := by
  subst b'
  subst k'
  rfl

private theorem cast_subst_rank {k k' k'' : ℕ} (e : k = k') (e' : k' = k'')
    (A : SmoothAt k) :
    cast (congrArg (fun t => SmoothAt t) e') (e ▸ A : SmoothAt k') =
      cast (congrArg (fun t => SmoothAt t) (e.trans e')) A := by
  cases e
  cases e'
  rfl

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
  {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C)
  (i : Fin C.length) (j : Fin r) (ha : 0 < (tablesEquiv (rowShape h) C w).1 i j)

/-- At a positive table entry the transported factor is the centered
Steinberg cut with that rank, column prefix and row phase. -/
def CyclicJacquetSteinbergCellModelStatement : Prop :=
  let k := (tablesEquiv (rowShape h) C w).1 i j
  let b := ∑ l with l < i, (tablesEquiv (rowShape h) C w).1 l j
  cast (congrArg (fun t => SmoothAt t) (tableTargetIndex_size w i j ha))
      (targetCellFactor w F T
        (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w))
        i (tableTargetIndex w i j ha)) =
    phasedSteinbergCut.{u, v} F (d + 1) b k ha (ζ ^ j.val)

set_option maxHeartbeats 4000000 in
theorem cyclicJacquetSteinbergCellModel :
    CyclicJacquetSteinbergCellModelStatement.{u, v} F h ζ w i j ha := by
  unfold CyclicJacquetSteinbergCellModelStatement
  dsimp only
  let a := tableSourceIndex w i j ha
  let b := tableTargetIndex w i j ha
  let k := (tablesEquiv (rowShape h) C w).1 i j
  have hr := tableSourceIndex_size w i j ha
  have ht := tableTargetIndex_size w i j ha
  have hb := tableSourceIndex_prefix w i j ha
  let s := (⟨j, a⟩ : (j : Fin (rowShape h).length) × Fin (source w j).length)
  let q := (⟨i, b⟩ : (i : Fin C.length) × Fin (target w i).length)
  have hs : ((rowShape h).flattenBlockEquiv (source w)).symm (targetGrouping w q) = s := by
    rw [targetGrouping_tableTargetIndex w i j ha, Equiv.symm_apply_apply]
  have hcast := targetCellFactor_eq_cast F T w (steinbergSourceCells.{u, v} F h ζ w)
    q s hs (hr.trans ht.symm)
  change cast (congrArg (fun t => SmoothAt t) ht) (targetCellFactor w F T
    (flattenedSourceFactor F T w (steinbergSourceCells.{u, v} F h ζ w)) i b) = _
  rw [hcast]
  rw [cast_subst_rank F (hr.trans ht.symm) ht]
  exact phasedSteinbergCut_cast F (d + 1) ((source w j).positive a) ha hb hr (ζ ^ j.val)

end Langlands.BaseChange.CyclicJacquetTableRefinement
