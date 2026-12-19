import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRadialTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceCoordinates

/-! # Detecting linear powers for a totally complex field -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic NumberField
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary ComplexPlace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
local notation "Test" => SmoothCompactKernel K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    MeasurableSpace (GeneralLinear k F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (k : ℕ) :
    BorelSpace (GeneralLinear k F) := ⟨rfl⟩
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

private theorem initial_ne_zero_of_trace_square_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (A : Test → (H →L[ℂ] H)) (hint : ∀ f, IsIntegratedOperator ν π f (A f))
    (g : ℕ → Test) {a : ℝ} (hf : IsScaledPowerFamily ν (fun j => (g j).val.val) a)
    (ht : operatorTrace (A (g 1)) ≠ 0) : A (g 0) ≠ 0 := by
  have hn : ∀ (y : G) (x : H), ‖π y x‖ = ‖x‖ := fun y x =>
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm : ∀ x : H, AEStronglyMeasurable (fun y => π y x) ν := fun x =>
    (show Continuous (fun y => π y x) from
      hu.1.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have he (j : ℕ) : hf.integrated π hn hm j = A (g j) := by
    ext1 x
    exact (hint (g j) x).symm
  intro h0
  have hmul := hf.integrated_mul π hn hm 0 0
  rw [he,he,h0,zero_mul] at hmul
  have hz : A (g 1) = 0 := (smul_eq_zero.mp hmul.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr hf.1.ne')
  exact ht (by rw [hz,operatorTrace_zero])

variable [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)]
  [BorelSpace (GeneralLinear (r+1) ℂ)] (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
  (n : ℕ) [NeZero n]

/-- The linear tensor with `j+1` factors as a smooth compact kernel. -/
def archLinearKernel (R : I → ℝ) (j : ℕ) : Test := by
  have hsm : archLinearPower μ n R j ∈ smoothFunctions K (r+1) :=
    prod_mem_archimedeanSmoothFunctions Finset.univ
      (fun v : I => fun y : G => linearPower (IsTotallyComplex.isComplex v) μ n (R v) j
        (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) y))
      (fun v _ => (linearPower_input (IsTotallyComplex.isComplex v) μ n (R v) j).2.2)
  refine ⟨⟨_,hsm⟩,?_⟩
  obtain ⟨a,ha⟩ := archLinearPower_scaled μ n ν
  obtain ⟨hp,hc,hs,_,he⟩ := ha R
  have h := (positiveConvolutionPower_continuous_hasCompactSupport ν hc hs j).2
  rw [he] at h
  have hn := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hp.ne')
  apply HasCompactSupport.intro h.isCompact
  intro x hx
  by_contra hx'
  apply hx
  apply subset_tsupport
  exact mul_ne_zero hn hx'

variable {μ n}

theorem HasArchPowerFactors.realizesKernel {R : NumberField.InfinitePlace K → ℝ}
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    {C : KPTraceCoverData hζ (r+1) c} {j : ℕ} {f u} (h : HasArchPowerFactors C μ R j f u) :
    RealizesKPSourceKernel f (archLinearKernel μ n R j) := h.linearTensor

variable [CompactSpace (AdeleQuotient K)] {S : KPLinearIndex K r}

theorem DetectsKPSourceByRadialSquares.linearPowers {radii : I → ℝ}
    (h : DetectsKPSourceByRadialSquares μ n S radii) :
    ∃ a : ℝ, KPTraceLinearPowers S (archLinearKernel μ n radii) a := by
  obtain ⟨w,hw,ht⟩ := h
  have hw' : archLinearKernel μ n radii 1 = w := Subtype.ext (Subtype.ext (funext hw))
  obtain ⟨a,ha⟩ := archLinearPower_scaled μ n ν
  refine ⟨a,ha radii,?_⟩
  apply initial_ne_zero_of_trace_square_ne_zero (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S) (kpLinearInfiniteOperator S)
    (kpLinearInfiniteOperator_integrated S) (archLinearKernel μ n radii) (a := a) (ha radii)
  rwa [hw']

end Langlands.KazhdanPatterson.KPArchRadial
