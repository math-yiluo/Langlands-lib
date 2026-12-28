import Langlands.Endoscopy.Weighted.RegularHaarChange
import Langlands.Endoscopy.Weighted.PositiveCompactUnit
import Langlands.Endoscopy.Weighted.PinnedAmbientIntegrals
import Langlands.Endoscopy.Weighted.UnitEvaluationProof

/-! # A regular group row with prescribed positive stabilizer mass -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField SimultaneousTransfer RationalLie
open Langlands.AlgebraicGeometry.PointTopology CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts
open CommonTwists

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace InducedRegular

omit [CharZero F] in
private theorem divided_compat {I : Subgroup P.R.G} (M : OrbitMeasure P.R.measure.μ I)
    {v : ℝ≥0} (hv : 0 < v) :
    QuotientIntegration.IsCompatible I P.R.measure.μ (v⁻¹ • M.dh) (v • M.ν) := by
  let _ := P.top.topX
  have := P.top.t2
  obtain ⟨W, hK, -⟩ := (unitTest P.A P.R P.top.space).1
  have h : UnitQuotientMeasures P.R.space W I P.R.measure.μ M.dh M.ν :=
    ⟨M.closed, P.R.measure.haar, M.haar, by rw [hK, P.R.measure.volume], M.compat⟩
  exact (h.divide hv).compatible

def dividedOrbit {I : Subgroup P.R.G} (M : OrbitMeasure P.R.measure.μ I)
    {v : ℝ≥0} (hv : 0 < v) : OrbitMeasure P.R.measure.μ I where
  closed := M.closed
  dh := v⁻¹ • M.dh
  haar := Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hv.ne')
  rightInv := by infer_instance
  ν := v • M.ν
  compat := divided_compat (P := P) M hv

end InducedRegular

private local instance (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left] :
    TopologicalSpace (rationalPoints S.toGrp) := rationalPointTopology F S.X

/-- The original regular formula in a fixed ambient metric. A single
torus realizes the connected centralizers of this matching row. -/
structure PositiveAmbient (j : P.L.rows.regular) (T : TwistedLeviModel A U m)
    (E : TwistChart U V) where
  metric : T.AmbientMetric.{0,w,e}
  ω : P.R.G →* ℂˣ
  character : AmbientWeight E ω
  orbit : ∀ r, OrbitMeasure P.R.measure.μ ((P.sums j).connected r)
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine torus.X.left]
  toral : IsTorus torus.toGrp
  points : ∀ r, rationalPoints torus.toGrp ≃ₜ* (P.sums j).connected r
  positive : ℝ≥0
  pos : 0 < positive
  mass : ∀ r, (orbit r).dh (powerLimitSet (ringChar 𝓀[F]) ((P.sums j).connected r)) = ↑positive
  formula : letI := P.top.topX
    ∀ r (ht : ∀ t : (P.sums j).connected r, ω t = 1)
      (hl : ∀ t : (P.sums j).connected r, ∀ g,
        metric.weight (E.ambient.symm (t.val * g)) = metric.weight (E.ambient.symm g))
      (f : P.R.X → ℂ), IsLocallyConstant f → HasCompactSupport f →
      let φ := twistedIntegrand P.R.space ((P.sums j).δ r) ((P.sums j).connected r)
        ((P.sums j).le_full r) ω ht f (fun g => metric.weight (E.ambient.symm g)) hl
      Integrable φ (orbit r).ν ∧ P.R.J P.R.measure.μ f (P.A.eval (P.index j r)) =
        T.discriminantAt (E.space.symm ((P.sums j).δ r)) * ∫ p, φ p ∂(orbit r).ν

namespace PositiveAmbient
attribute [instance] affine
variable (W : PositiveAmbient j T E)

/-- Compact mass in the original measure, before passage to the cover. -/
def volume : ℝ≥0 := (LieSumData.compactOrder W.torus W.toral : ℝ≥0) * W.positive

theorem volume_pos : 0 < W.volume :=
  mul_pos (by exact_mod_cast LieSumData.compactOrder_pos W.toral) W.pos

theorem unit (r : P.Rep j) : CompactUnit (W.volume⁻¹ • (W.orbit r).dh) :=
  compactUnit_of_positive W.toral (W.points r) _ W.pos (W.mass r)

def chart : TwistChart (Q := P.divideAt j W.volume W.volume_pos) U V :=
  ⟨E.ambient, E.space, E.left, E.right, E.level, E.origin⟩

/-- Produce the ambient integral input for the compact-unit calculation
at the singleton restriction. -/
def normalized : AmbientIntegrals T W.chart where
  metric := W.metric
  ω := W.ω
  character := ⟨W.character.restrict, W.character.compact, W.character.unit, W.character.derived⟩
  original _ r := {
    orbit := InducedRegular.dividedOrbit (P := P) (W.orbit r) W.volume_pos
    unit := W.unit r
    formula := by
      intro ht hl f hf hs
      have h := W.formula r ht hl f hf hs
      refine ⟨h.1.smul_measure_nnreal, ?_⟩
      let φ := twistedIntegrand P.R.space ((P.sums j).δ r) ((P.sums j).connected r)
        ((P.sums j).le_full r) W.ω ht f (fun g => W.metric.weight (E.ambient.symm g)) hl
      change (W.volume : ℂ) * P.R.J P.R.measure.μ f (P.A.eval (P.index j r)) =
        T.discriminantAt (E.space.symm ((P.sums j).δ r)) * ∫ p, φ p ∂W.volume • (W.orbit r).ν
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, h.2, mul_left_comm]
  }

end PositiveAmbient
end Langlands.Endoscopy.Weighted.Unramified
