import Langlands.Covering.KazhdanPatterson.KPBlockCentralAverage
import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaStatement
import Langlands.Automorphic.BlockShapeLeviIdeleOrbit

/-! # Descent of the automorphic covering test to split averages -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory NumberField

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Analysis Langlands.HarmonicAnalysis IsDedekindDomain KTheory
open NormalizedTwoCocycle.Extension (projection)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

/-- The split average in log idele norm for the trivial split character. -/
def kpArchSplitAverage (k : SmoothCompactKernel K r) (g : InfiniteAdelicGL K r) : ℂ :=
  ∫ t : ℝ, k.val.val (kpLogScalar K r t * g)

theorem kpBlockCentralAverage_zero (k : SmoothCompactKernel K r) :
    kpBlockCentralAverage K r 0 k = kpArchSplitAverage k := by
  funext g
  simp [kpBlockCentralAverage, kpArchSplitAverage]

/-- Equal split averages give the same integrated action on representations
with trivial split character. -/
theorem integratedKernel_eq_of_splitAverage_eq [MeasurableSpace (InfiniteAdelicGL K r)]
    [BorelSpace (InfiniteAdelicGL K r)] (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : InfiniteAdelicGL K r →* H →L[ℂ] H) (hπ : IsUnitaryRepresentation π) (hr : 0 < r)
    (hc : ∀ t w, π (kpLogScalar K r t) w = w) {k l : SmoothCompactKernel K r}
    (he : kpArchSplitAverage k = kpArchSplitAverage l) :
    integratedKernel m π hπ k = integratedKernel m π hπ l := by
  ext1 w
  have hw (t : ℝ) : π (kpLogScalar K r t) w = Complex.exp (↑(t * 0) * Complex.I) • w := by simp [hc]
  rw [integratedKernel_eq_kpBlockCentralAverage m π hπ hr k 0 w hw,
    integratedKernel_eq_kpBlockCentralAverage m π hπ hr l 0 w hw, kpBlockCentralAverage_zero,
    kpBlockCentralAverage_zero, he]

namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

local notation "jInf" => C.traceInfiniteMap hr h1
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- The chosen infinite splitting sends every positive common scalar to the
subgroup divided out in the automorphic quotient. -/
theorem traceInfiniteMap_mem_splitCentreLift (t : ℝ) :
    jInf (kpLogScalar K (r+1) t) ∈ kpSplitCentreLift C.datum := by
  let x := PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ))
  let u := Units.map (NNReal.rpowMonoidHom ((n : ℝ)⁻¹)) x
  have hu : u ^ n = x := Units.ext (NNReal.rpow_inv_natCast_pow x.val (NeZero.ne n))
  let a := Matrix.GeneralLinearGroup.scalar (Fin (r+1)) (PositiveRealIdeles.infinite K u)
  refine Subgroup.subset_closure ⟨jInf a, ?_, ?_⟩
  · rw [C.projection_traceInfiniteMap]
    exact ⟨PositiveRealIdeles.full K u, ⟨u,rfl⟩,
      AdelicGL.scalar_infiniteIdelesInclusion K (r+1) (PositiveRealIdeles.infinite K u)⟩
  · dsimp only [a]
    rw [← map_pow, ← map_pow, ← map_pow, hu]
    rfl

theorem traceInfiniteMap_scalar_action :
    letI := C.topology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (t : ℝ),
      kpL2RightAction ν hν (jInf (kpLogScalar K (r+1) t)) = 1 := by
  let := C.topology
  intro ν hν t
  exact kpL2RightAction_eq_one_of_mem_splitCentreLift C.datum ν hν
    (C.traceInfiniteMap_mem_splitCentreLift hr h1 t)

variable (V : Finset (HeightOneSpectrum (𝓞 K)))
  (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)

/-- The entire labelled trace test, including the finite factors, only
depends on the split average of the archimedean test. -/
theorem traceTest_eq_of_splitAverage_eq :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) {k l : SmoothCompactKernel K (r+1)},
      kpArchSplitAverage k = kpArchSplitAverage l →
      C.traceTest hr h1 V D m ν hν B d t μ f k = C.traceTest hr h1 V D m ν hν B d t μ f l := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  intro ν hν hfin B d t μ hμ f k l he
  let π := (kpLabelAction hν C.ε.val B d t).comp jInf
  have hπ : IsUnitaryRepresentation π := kpInfiniteRestriction_unitary hν jInf
    (C.continuous_infinite_orbit hr h1 ν hν hfin) _ (kpLabelSpace_invariant hν C.ε.val B d t)
  have hc (s : ℝ) (w : kpLabelSpace hν C.ε.val B d t) : π (kpLogScalar K (r+1) s) w = w :=
    Subtype.ext (LinearMap.congr_fun (C.traceInfiniteMap_scalar_action hr h1 ν hν s) w.val)
  have hi := integratedKernel_eq_of_splitAverage_eq m π hπ (Nat.succ_pos r) hc he
  unfold traceTest kpLabelTestOperator kpLevelTestOperator
  rw [hi]

end KPTraceCoverData
end Langlands.KazhdanPatterson
