import Langlands.Covering.KazhdanPatterson.KPJointFullSupport
import Langlands.Covering.KazhdanPatterson.KPJointSplitOperator

/-! # Product operators for split averages -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
open _root_.MeasureTheory MeasureTheory.Measure Langlands.Analysis
open scoped NNReal

variable {G B Y P M H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
    [LocallyCompactSpace P] [SecondCountableTopology P]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ProductAssembly G B Y) (e : Y ≃ₜ* P × M)
    (α : Measure P) [α.IsHaarMeasure] (c : ℂ) (δ : Measure M) [δ.IsHaarMeasure]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure B) [ν.IsHaarMeasure] (η : Measure Y) [η.IsHaarMeasure]

/-- The factor converting the assembled product of two actions to the normalized
split integral. Both Haar comparisons use the same reference measure. -/
def splitScale : ℂ :=
  ((haarScalarFactor ((α.prod δ).map e.symm) η : ℝ) : ℂ) * c⁻¹ / (q.scale μ ν η : ℂ)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [SecondCountableTopology Y]
    [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space M] in
theorem splitScale_ne_zero (hc : c ≠ 0) : q.splitScale e α c δ μ ν η ≠ 0 := by
  have := e.symm.isHaarMeasure_map (α.prod δ)
  have hs := haarScalarFactor_pos_of_isHaarMeasure ((α.prod δ).map e.symm) η
  unfold splitScale
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by exact_mod_cast hs.ne'))
    (inv_ne_zero hc)) (Complex.ofReal_ne_zero.mpr (q.scale_pos μ ν η).ne')

variable (π : Representation ℂ M H) (hn : ∀ m x, ‖π m x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun m => π m x)

/-- Pull an isometric representation back along the second split coordinate. -/
def splitAction : Y →* H →L[ℂ] H where
  toFun y := (π (e y).2).mkContinuous 1 (fun x => by rw [one_mul, hn])
  map_one' := by
    ext1 x
    change π (e 1).2 x = x
    rw [map_one, Prod.snd_one, map_one]
    rfl
  map_mul' y z := by
    ext1 x
    change π (e (y * z)).2 x = π (e y).2 (π (e z).2 x)
    rw [map_mul, Prod.snd_mul, map_mul]
    rfl

omit [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [IsTopologicalGroup P] [MeasurableSpace P]
    [BorelSpace P] [LocallyCompactSpace P] [SecondCountableTopology P] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [CompleteSpace H] in
include hc in
theorem continuous_splitAction (x : H) : Continuous fun y => splitAction e π hn y x :=
  (hc x).comp e.continuous.snd

variable {q} {k : Y → ℂ} {a : G → ℂ} {b : B → ℂ}

/-- The finite action is applied after the archimedean action. The scalar is
independent of both tests. -/
theorem Factors.split_operator (h : q.Factors k a b) (hk : Continuous k) (hK : HasCompactSupport k)
    (ha : Integrable a μ) (hb : Integrable b ν) :
    kpTraceSplitOperator e α c δ π hn hc hk hK = q.splitScale e α c δ μ ν η •
      (integratedIsometricAction ν ((splitAction e π hn).comp q.finite)
        (fun y => hn (e (q.finite y)).2)
        (fun x => ((continuous_splitAction e π hn hc x).comp q.continuous_finite).aestronglyMeasurable) b hb *
       integratedIsometricAction μ ((splitAction e π hn).comp q.arch)
        (fun y => hn (e (q.arch y)).2)
        (fun x => ((continuous_splitAction e π hn hc x).comp q.continuous_arch).aestronglyMeasurable) a ha) := by
  ext1 x
  rw [kpTraceSplitOperator.full e α c δ π hn hc η hk hK, _root_.smul_apply]
  have hp := q.product_integral μ ν η (splitAction e π hn) (fun y => hn (e y).2)
    (continuous_splitAction e π hn hc) a ha b hb k hk h x
  refine Eq.trans ?_ (congrArg (fun z => q.splitScale e α c δ μ ν η • z) hp.symm)
  dsimp only [splitScale]
  rw [smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (q.scale_pos μ ν η).ne'),
    NNReal.smul_def, mul_smul, Complex.coe_smul]
  rfl

end Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly
