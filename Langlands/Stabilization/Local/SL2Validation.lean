import Langlands.Stabilization.Local.SL2Chart
import Langlands.Stabilization.Local.SL2Spherical

/-! # Split regular validation of the nonarchimedean defect for SL₂ -/

noncomputable section
open Real MeasureTheory Classical
namespace Langlands.Stabilization.Local.SL2Check
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
attribute [local instance] intsMeasurable intsBorel
local instance torusTD : TotallyDisconnectedSpace torus.G := torus.td

/-- The regular weighted integral in the same upper chart as `weighted`. -/
def weightedAt (u : Regular) : ℂ :=
  ∫ y : ℤ_[3], spherical (orbitPoint u y) * weight (y / difference u.val) ∂dy

/-- Fourier inversion at signed height `n` for `z = χ(3)`. -/
def spectrum (n : ℤ) (z : ℂ) : ℂ := traceValue z * z ^ n

/-- Upper chamber, with the symmetric boundary convention. -/
def chamber (n : ℤ) : ℂ := if n > 0 then 1 else if n < 0 then 0 else 1 / 2

def ordinary := fromValues fun u => weightedAt u - circleAverage (spectrum (degree u.val)) 0 1

/-- The two levels in the rank-one recursion. -/
abbrev levels (i : Bool) : Tests := cond i source torus.orb.compact

/-- The off-diagonal compact map is zero on the spherical line, as checked
on every height in `ValidationStatement`. -/
def system : CompactSystem levels where
  cφ l g := by
    cases l <;> cases g
    · exact torus.orb.compact.classOf
    · exact 0
    · exact 0
    · exact source.classOf
  diag := by intro i; cases i <;> rfl
  off := by intro l g h; cases l <;> cases g <;> first | rfl | exact (h (by decide)).elim

/-- The input row at both levels. -/
def raw (u : Regular) : ∀ i, (levels i).Test →ₗ[ℂ] ℂ
  | false => (delta u).comp torus.orb.compact.classOf
  | true => (weightedAt u) • LinearMap.id

/-- The compact invariant row. -/
def compact (u : Regular) : CompactSystem.Row levels ℂ
  | false => delta u
  | true => fromValues weightedAt (delta u)

/-- The principal split datum on the spherical line. The split proper
centralizer torus is not elliptic. -/
def principalSystem : StableSystem (fun _ : Unit => source) (fun _ => source) Unit where
  proj _ := LinearMap.id
  onto _ := Function.surjective_id
  dim _ := 3
  Proper _ := Empty
  child _ := Empty.elim
  smaller _ := Empty.elim
  pair _ := Empty.elim
  rows _ := Empty.elim
  transfer _ := Empty.elim
  isTransfer _ s := s.elim

def endoscopic : Dist torus.orb.compact →ₗ[ℂ] Dist source :=
  EndoscopicFamily.principalIntegral principalSystem (fun _ => ordinary) ()

def traceParam (u : Regular) : ℚ_[3] := (u.val : ℚ_[3]) + ↑u.val⁻¹

def test (c : ℂ) : Epsilon.tests00 source traceParam ∅ :=
  ⟨source.classOf c, by simp [Epsilon.tests00]⟩

def defectMap := Epsilon.epsilon torus source traceParam ∅ {u : T | difference u ≠ 0}
  ordinary endoscopic

/-- Compact inversion and rank-one recursion, explicit ordinary and endoscopic
values, and the defect identity on the whole split regular locus. -/
def ValidationStatement : Prop :=
  (∀ (R : ℝ), 0 < R → R < 1 / 3 → ∀ (n : ℤ),
    compactCoefficient (spectrum n) (chamber n) R = 0) ∧
  (∀ u : Regular, system.Recursion (raw u) (compact u)) ∧
  (∀ c : ℂ, ordinary (delta point) (test c).val = c * (7 / 6) ∧
    endoscopic (delta point) (test c).val = c * (7 / 6) ∧
    compact point true (test c).val = c * (2 / 3)) ∧
  (∀ (R : ℝ), 0 < R → R < 1 / 3 →
    compact point true (test 1).val = weighted - compactCoefficient normalizedTrace (1 / 2) R) ∧
  defectMap = 0 ∧ ∀ (u : Regular) (c : ℂ),
    torus.orb.almost.eval u.val (defectMap (test c)) =
      endoscopic (delta u) (test c).val - ordinary (delta u) (test c).val

end Langlands.Stabilization.Local.SL2Check
