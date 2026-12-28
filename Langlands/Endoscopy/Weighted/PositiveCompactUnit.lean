import Langlands.Endoscopy.Weighted.EpsilonHaarLink
import Langlands.Endoscopy.Weighted.PositiveFaceMass

/-! # Recovering a compact normalization from the positive subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard CentralProjection RationalLie
open scoped ValuativeRel CategoryTheory.MonObj NNReal ENNReal

universe t a b i j k
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]

private local instance (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left] :
    TopologicalSpace (rationalPoints S.toGrp) := rationalPointTopology F S.X

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- A positive subgroup of mass `b` determines the mass of the largest
compact, in any topological realization of the torus. -/
theorem compactUnit_of_positive {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (hT : IsTorus T.toGrp)
    (f : rationalPoints T.toGrp ≃ₜ* H) (dt : Measure H) [dt.IsHaarMeasure]
    {b : ℝ≥0} (hb : 0 < b) (hm : dt (powerLimitSet (ringChar 𝓀[F]) H) = ↑b) :
    CompactUnit (((LieSumData.compactOrder T hT : ℝ≥0) * b)⁻¹ • dt) := by
  let : MeasurableSpace (rationalPoints T.toGrp) := borel _
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let K := rationalCommonNormKernel T.toGrp
  let J := torusPositive T hT
  have hc : IsCompact (K : Set (rationalPoints T.toGrp)) := torusNormKernelCompactness F T.toGrp hT
  obtain ⟨ho, -, hp, -⟩ := torusPositive_properties T hT
  have hk := Subgroup.isOpen_mono hp ho
  let ν := dt.map f.symm
  have : ν.IsHaarMeasure := f.symm.isHaarMeasure_map dt
  have hj : ν (J : Set (rationalPoints T.toGrp)) = ↑b :=
    (powerLimitSet_mass (ringChar 𝓀[F]) f.symm (mG := dt) (ν := ν) rfl).trans hm
  let v := (LieSumData.compactOrder T hT : ℝ≥0) * b
  have hv : 0 < v := mul_pos (by exact_mod_cast LieSumData.compactOrder_pos hT) hb
  have hv' : dt (f.symm ⁻¹' (K : Set (rationalPoints T.toGrp))) = ↑v := by
    have hf : Measurable f.symm := f.symm.continuous.measurable
    rw [← Measure.map_apply hf hk.measurableSet]
    change ν _ = _
    rw [← Haar.relIndex_mul_measure ν K J hc hk ho hp, hj]
    simp only [v, ENNReal.coe_mul, ENNReal.coe_natCast]
    rfl
  refine ⟨K.comap f.symm.toMulEquiv.toMonoidHom,
    f.symm.toHomeomorph.isCompact_preimage.mpr hc, ?_, ?_⟩
  · intro C hC
    exact Subgroup.map_le_iff_le_comap.mp
      (compactSubgroup_le_rationalCommonNormKernel T.toGrp _ (hC.image f.symm.continuous))
  · change (v⁻¹ • dt) (f.symm ⁻¹' (K : Set (rationalPoints T.toGrp))) = 1
    rw [Measure.smul_apply, hv', ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul,
      inv_mul_cancel₀ hv.ne', ENNReal.coe_one]

namespace LieEvaluation
variable {L R : LieEvaluation.{t,a,b,i,j,k} F} {x : L.α} {y : R.α} {m n : ℝ≥0}

/-- A single torus on the first side suffices. The vertex charts
transport its rational points to every matched stabilizer. -/
def volumeChartOfPositive [T2Space (L.data x).G] [SecondCountableTopology (L.data x).G]
    [(L.data x).dg.IsMulRightInvariant] (hm : 0 < m) (hn : 0 < n)
    (hT : IsTorus T.toGrp) (f : (L.data x).TorusIdentifications T)
    (e : (L.data x).C ≃ (R.data y).C)
    (V : ∀ c, (L.data x).VertexChart (R.data y) c (e c))
    {b : ℝ≥0} (hb : 0 < b)
    (hl : ∀ c, (L.measures x).dt c ((L.data x).positiveSet c) = ↑(m * b))
    (hr : ∀ c, (R.measures y).dt (e c) ((R.data y).positiveSet (e c)) = ↑(n * b)) :
    L.VolumeChart R x y m n where
  classes := e
  charts := V
  volume _ := (LieSumData.compactOrder T hT : ℝ≥0) * b
  pos _ := mul_pos (by exact_mod_cast LieSumData.compactOrder_pos hT) hb
  left_mass c := by
    rw [mul_left_comm]
    exact compactUnit_of_positive hT (f c) _ (mul_pos hm hb) (hl c)
  right_mass c := by
    rw [mul_left_comm]
    let g := subgroupContinuousMulEquiv (V c).conjugate _ _ (V c).mem
    exact compactUnit_of_positive hT ((f c).trans g) _ (mul_pos hn hb) (hr c)

end LieEvaluation
end Langlands.Endoscopy.Weighted
