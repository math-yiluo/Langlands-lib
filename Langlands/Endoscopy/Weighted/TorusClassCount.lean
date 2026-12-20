import Langlands.Endoscopy.Weighted.WeightedCount
import Langlands.Endoscopy.Weighted.TorusLieMeasure
import Langlands.Endoscopy.Weighted.ReductionHaarProof
import Langlands.Endoscopy.Weighted.StableMeasureProof

/-! # Counting the unit with positive subgroup normalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open Plancherel QuotientIntegration TopologicalSpace
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type*} [Field F] {D : LieSumData F}

/-- Divide the stabilizer measures by a common mass, keeping the ambient
measure unchanged. -/
def Measures.divide (m : D.Measures) (a : ℝ≥0) (ha : 0 < a) : D.Measures where
  dt c := a⁻¹ • m.dt c
  haar c := Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero ha.ne')
  right c := by infer_instance
  ν c := a • m.ν c
  compatible c := by
    have h := m.compatible c
    let H := stabilizer D.G (D.point c)
    have eq (g : D.G → ℂ) : quotientAverage H (a⁻¹ • m.dt c) g =
        fun q => a⁻¹ • quotientAverage H (m.dt c) g q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure]
    constructor
    · intro h0
      apply h.nonzero
      rw [← inv_smul_smul₀ ha.ne' (m.ν c), h0, smul_zero]
    · have := h.regular
      infer_instance
    · exact fun x => (h.right_invariant x).smul_measure a
    · intro g hg hs
      rw [eq]
      exact ((h.averaging_integrable g hg hs).smul ((a⁻¹ : ℝ≥0) : ℝ)).smul_measure_nnreal
    · intro g hg hs
      rw [eq, integral_smul_nnreal_measure]
      simp only [NNReal.smul_def, NNReal.coe_inv]
      rw [integral_smul, smul_inv_smul₀ (show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne')]
      exact h.integral_formula g hg hs

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]

/-- Pull back the maximal compact subgroup along the stabilizer chart. -/
def compactStabilizer (f : D.TorusIdentifications T) (c : D.C) :
    Subgroup (stabilizer D.G (D.point c)) :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  (rationalCommonNormKernel T.toGrp).comap (f c).symm.toMulEquiv.toMonoidHom

/-- The order of the quotient of the maximal compact by the positive subgroup. -/
def compactOrder (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) : ℕ :=
  (torusPositive T hT).relIndex (rationalCommonNormKernel T.toGrp)

theorem compactOrder_pos (hT : IsTorus T.toGrp) : 0 < compactOrder T hT := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  have hc := torusNormKernelCompactness F T.toGrp hT
  have := Haar.finiteIndex_subgroupOf_compact_open _ _ hc (torusPositive_properties T hT).1
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero
    (H := (torusPositive T hT).subgroupOf (rationalCommonNormKernel T.toGrp)))

/-- Discriminant-weighted sum over rational classes, with the index for
mass one on the positive subgroup included exactly once. -/
def torusClassCount (K : OpenSubgroup D.G) (f : D.TorusIdentifications T)
    (hT : IsTorus T.toGrp) : ℂ :=
  letI := Fintype.ofFinite D.C
  (compactOrder T hT : ℂ)⁻¹ * ∑ c, (lieDiscriminantFactor F (D.point c) : ℂ) *
    ((D.weightedCount c K (compactStabilizer f c)).toReal : ℂ)

theorem InducedByTorus.torusClassCount_eq [T2Space D.G] [SecondCountableTopology D.G]
    {m : D.Measures} {f : D.TorusIdentifications T} {dt : pointMeasure T}
    (h : InducedByTorus f dt m) (hT : IsTorus T.toGrp)
    {a : ℝ≥0} (ha : 0 < a) (hm : dt (torusPositive T hT : Set (rationalPoints T.toGrp)) = ↑a)
    (K : OpenSubgroup D.G) (hK : IsCompact (K : Set D.G)) (hkg : D.dg (K : Set D.G) = 1)
    (hk : ∀ c (g k : D.G), k ∈ K → D.weightedUnit c (Quotient.mk _ (g * k)) =
      D.weightedUnit c (Quotient.mk _ g)) :
    torusClassCount K f hT = (a : ℂ) * D.value m (fun _ => 1) := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel _
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let P := torusPositive T hT
  let V := rationalCommonNormKernel T.toGrp
  have hv : IsCompact (V : Set (rationalPoints T.toGrp)) := torusNormKernelCompactness F T.toGrp hT
  obtain ⟨ho, -, hp, -⟩ := torusPositive_properties T hT
  have vo := Subgroup.isOpen_mono hp ho
  let b : ℝ≥0 := (compactOrder T hT : ℝ≥0) * a
  have hb : 0 < b := mul_pos (by exact_mod_cast compactOrder_pos hT) ha
  have hc (c : D.C) : IsCompact (compactStabilizer f c : Set (stabilizer D.G (D.point c))) :=
    (f c).symm.toHomeomorph.isCompact_preimage.mpr hv
  have hmax (c : D.C) (J : Subgroup (stabilizer D.G (D.point c)))
      (hj : IsCompact (J : Set (stabilizer D.G (D.point c)))) : J ≤ compactStabilizer f c := by
    apply Subgroup.map_le_iff_le_comap.mp
    exact compactSubgroup_le_rationalCommonNormKernel T.toGrp _ (hj.image (f c).symm.continuous)
  let n := m.divide b hb
  have hn (c : D.C) : n.dt c (compactStabilizer f c : Set (stabilizer D.G (D.point c))) = 1 := by
    have hf : Measurable (f c) := (f c).continuous.measurable
    have hg : Measurable (f c).symm := (f c).symm.continuous.measurable
    have hdt : (m.dt c).map (f c).symm = dt := by
      rw [h c, Measure.map_map hg hf]
      simp only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply, Measure.map_id']
    have hmass : m.dt c (compactStabilizer f c : Set (stabilizer D.G (D.point c))) = ↑b := by
      change m.dt c ((f c).symm ⁻¹' (V : Set (rationalPoints T.toGrp))) = _
      rw [← Measure.map_apply hg vo.measurableSet, hdt]
      have : dt.IsHaarMeasure := hdt ▸ (f c).symm.isHaarMeasure_map (m.dt c)
      rw [← Haar.relIndex_mul_measure dt V P hv vo ho hp, hm]
      simp only [b, compactOrder, ENNReal.coe_mul, ENNReal.coe_natCast]
      rfl
    change (b⁻¹ • m.dt c) _ = _
    rw [Measure.smul_apply, hmass, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul, inv_mul_cancel₀ hb.ne',
      ENNReal.coe_one]
  have eq : torusClassCount K f hT = (compactOrder T hT : ℂ)⁻¹ * D.value n (fun _ => 1) := by
    simp only [torusClassCount, value, lieClassSum, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (D.unitTerm_eq_count c n K hK hkg _ (hc c) (hmax c) (hn c) (hk c)).symm
  rw [eq, D.value_scale m n (inv_pos.mpr hb) (fun _ => rfl)]
  have hne : (compactOrder T hT : ℂ) ≠ 0 := by exact_mod_cast (compactOrder_pos hT).ne'
  simp only [NNReal.coe_inv, Complex.ofReal_inv, inv_inv, b, NNReal.coe_mul, NNReal.coe_natCast,
    Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

open Nonstandard

/-- At a local ordinary row the integral subgroup has mass one and the
weight is constant under its right action. -/
theorem torusClassCount_local {Γ : Type*} [Group Γ] [Finite Γ] {A : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* A.datum.Aut} {S : Set A.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : LocalLieFamily C e) (b : RegularParameter π ρ S)
    {f : (U.family.data b).TorusIdentifications T} {dt : pointMeasure T}
    (h : InducedByTorus f dt (U.family.measures b)) (hT : IsTorus T.toGrp)
    {a : ℝ≥0} (ha : 0 < a) (hm : dt (torusPositive T hT : Set (rationalPoints T.toGrp)) = ↑a) :
    torusClassCount ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩ f hT =
      (a : ℂ) * U.family.value b (fun _ => 1) := by
  have : T2Space (U.family.data b).G := rationalPoint_t2Space F C.G
  have : SecondCountableTopology (U.family.data b).G := rationalPoint_secondCountableTopology F C.G
  exact h.torusClassCount_eq hT ha hm
    ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩
    C.B.isCompact_integralPoints_localField (RationalLie.groupHaar_self C.B)
    (U.weightedUnit_mul_integral b)

end Langlands.Endoscopy.Weighted.LieSumData
