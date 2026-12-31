import Langlands.Endoscopy.TwistedAubert.ChartReadout
import Langlands.Endoscopy.TwistedAubert.ChartComparison
import Langlands.Endoscopy.TwistedAubert.RowIntegral

/-! # Integral charts from the orbital evaluation formula -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining MeasureTheory
open Aubert.ActualCutComplex
open scoped Classical
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ}
  {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)
local notation "𝕋" => E.canonicalTopologicalData
local instance orbitalTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance orbitalTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency.types false

variable {ψ : UnitaryAdditiveCharacter E.Carrier}
  (ν : LocalFactor.PadicAbelian.SelfDualHaar E.canonicalTopologicalData ψ)

/-- One choice of orbit data supplies both the induced isomorphism and the
measure correction on the Levi grade. -/
def orbitalChart (hn : 0 < n) (s : Cuts n)
    (O : SupportOrder 𝕋 L.shape (Aubert.ActualCutComplex.shape s)) (i : Fin O.length)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)) (hx : x.cell.val = O.index i) :
    letI : MeasurableSpace E.Carrier := borel _
    L.RowIntegralChart O i x ν.val.measure := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let : MeasurableSpace E.Carrier := borel _
  let : BorelSpace E.Carrier := ⟨rfl⟩
  let C := Aubert.ActualCutComplex.shape s
  let D := x.orbitData 𝕋 hn
  have hint := x.orbitValue_integral D ν.val.measure
  refine ⟨L.sortedChart O i x hx D, L.rowReadout O i x hx D,
    L.rowReadout_separates O i x hx D, L.rowReadout_at_one O i x hx D,
    Units.mk0 hint.choose hint.choose_spec.1, ?_⟩
  intro a ha k
  obtain ⟨g,hg,he⟩ := L.rowReadout_orbit O i x hx D a ha
  have hi := hint.choose_spec.2 L.source g k
  have hfun : (fun z => Induction.eval _ _ g.val ((x.kernelPoint E.Carrier z).val.val *
      C.leviInParabolic E.Carrier k.val)) =
      L.orbitIntegrand x a (C.leviEmbedding E.Carrier k.val) := by
    funext z
    rw [hg, Subgroup.coe_mul, x.kernelPoint_val E 𝕋, ← mul_assoc]
    rfl
  rw [hfun] at hi
  rw [he]
  exact hi

theorem hasRowCharts (hn : 0 < n) : HasRowCharts ν L :=
  fun s O i x hx => ⟨L.orbitalChart ν hn s O i x hx⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
