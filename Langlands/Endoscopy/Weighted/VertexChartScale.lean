import Langlands.Endoscopy.Weighted.PinnedBarredMeasures
import Langlands.Endoscopy.Weighted.TorusClassCount

/-! # Classwise compact volumes in Lie vertex charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData
open MeasureTheory QuotientIntegration RationalLie
open scoped NNReal

universe t a b i j k a' b' i' j' k'
variable {F : Type t} [Field F] {D : LieSumData.{t,a,b,i,j,k} F}

/-- Divide each stabilizer Haar measure by its own positive mass and
multiply the corresponding quotient measure by the same number. -/
def Measures.divideClasses (m : D.Measures) (v : D.C → ℝ≥0) (hv : ∀ c, 0 < v c) :
    D.Measures where
  dt c := (m.divide (v c) (hv c)).dt c
  haar c := (m.divide (v c) (hv c)).haar c
  right c := (m.divide (v c) (hv c)).right c
  ν c := (m.divide (v c) (hv c)).ν c
  compatible c := (m.divide (v c) (hv c)).compatible c

theorem term_divideClasses [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : D.Measures) (v : D.C → ℝ≥0) (hv : ∀ c, 0 < v c) (c : D.C) :
    D.term (m.divideClasses v hv) c = (v c : ℂ) * D.term m c := by
  unfold term weightedLieIntegral arthurIntegral
  rw [show (m.divideClasses v hv).ν c = v c • m.ν c from rfl,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  ac_rfl

namespace VertexChart
variable {A : LieDescentRow.{t,a,b,i,j,k} F} {B : LieDescentRow.{t,a',b',i',j',k'} F}
  [T2Space A.D.G] [SecondCountableTopology A.D.G] [A.D.dg.IsMulRightInvariant]

/-- The compact volumes of matched classes may vary with the class.
Cancel their common value on the two quotient measures after comparing
the standardized rows. -/
def matchedCoordinates (e : A.D.C ≃ B.D.C) (v : A.D.C → ℝ≥0) (hv : ∀ c, 0 < v c)
    (hm : ∀ c, CompactUnit ((v c)⁻¹ • A.m.dt c))
    (hn : ∀ c, CompactUnit ((v c)⁻¹ • B.m.dt (e c)))
    (c : A.D.C) (V : A.D.VertexChart B.D c (e c)) :
    LieDescentRow.Coordinates A B c (e c) := by
  let A' : LieDescentRow F := { A with m := A.m.divideClasses v hv }
  let B' : LieDescentRow F :=
    { B with m := B.m.divideClasses (fun d => v (e.symm d)) (fun d => hv (e.symm d)) }
  have ha : A'.m.Standard := hm
  have hb : B'.m.Standard := by
    intro d
    change CompactUnit ((v (e.symm d))⁻¹ • B.m.dt d)
    obtain ⟨c, rfl⟩ := e.surjective d
    rw [Equiv.symm_apply_apply]
    exact hn c
  let Z := coordinates (A := A') (B := B') (c := c) (d := e c) V ha hb
  have h : MeasurePreserving Z.E (v c • A.m.ν c) (v (e.symm (e c)) • B.m.ν (e c)) := Z.measure
  rw [Equiv.symm_apply_apply] at h
  have h' := h.smul_measure (v c)⁻¹
  rw [inv_smul_smul₀ (hv c).ne', inv_smul_smul₀ (hv c).ne'] at h'
  exact ⟨Z.group, Z.lie, Z.action, Z.lattice, Z.r, Z.rational, Z.point, Z.E, Z.quotient,
    h', Z.realMap, Z.volume, Z.vertices⟩

end VertexChart
end Langlands.Endoscopy.Weighted.LieSumData
