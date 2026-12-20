import Langlands.Endoscopy.Weighted.RefinedUnit
import Langlands.Endoscopy.Weighted.CentralProjection.DoubleCosetMeasureProof

/-! # Splitting the restricted orbital integral over the simply connected classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open RefinedUnit CentralProjection MulAction MeasureTheory QuotientIntegration ActionOrbital

universe u v w z p l m n

/-- The restricted integral over the quotient by the stabilizer of `X` splits
into a sum over the classes `c` of `SCOrbitIndex π X₀`: the term of `c` is the
character value at the representative `RefinedUnit.rep r π X₀ c` times the
weighted orbital integral at `y c` over the quotient by its stabilizer in `H`.
The split is `CentralProjection.doubleCosetMeasure` on the charts of
`RefinedUnit.chartStabilizer`, evaluated on each chart by `RefinedUnit.onChart`. -/
theorem refinedUnit : RefinedUnitStatement.{u,v,w,z,p,l,m,n} := by
  intro D H R S V₀ V W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ hj r π X₀ _ X
    hle hT hp hg pr he hi k k' hk y hy _ _ _ _ ν ν' hm e Z hZ ω hω v hv hωj hvR w hw hf
  let hs := fun c => chartStabilizer j X pr he hi (rep r π X₀ c).val (y c) (hy c)
  have h := doubleCosetMeasure.{u,v,p} j hj r.range (stabilizer D X) hle hg (rep r π X₀)
    (doubleCosets j r π X₀ _ hT hp) (fun c => stabilizer H (y c)) hs ν ν' hm
  refine (h.2.2.2 _ hf).trans (Finset.sum_congr rfl ?_)
  intro c _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (onChart j X pr he k k' hk _ _ (hy c) (hs c) e hZ ω hω v hv
    hωj (hvR (scOrbitTransporter π X₀ c)) (w c) (hw c))

end Langlands.Endoscopy.Weighted
