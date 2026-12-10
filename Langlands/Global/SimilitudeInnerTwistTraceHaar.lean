import Langlands.Shimura.PEL.HarrisKottwitzCentralizerProductMeasure
import Langlands.Global.SimilitudeFiniteTraceProductExistence
import Langlands.Global.SimilitudeSliceNormOne

/-! # A trace-compatible choice of Haar measures for a hermitian twist -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Shimura.KottwitzGlobal

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [Nontrivial B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "Fv" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (Fv v ⊗[ℚ] B)
local notation "J" s:max v:max => AlgebraInvolution.similitudes
  (AlgebraInvolution.baseChange s (Fv v))
local notation "L" s:max v:max => AlgebraInvolution.similitudeLieAlgebra
  (AlgebraInvolution.baseChange s (Fv v))
local notation "K₁" s:max v:max Λ:max => AlgebraInvolution.orderCongruenceSubgroup
  (AlgebraInvolution.baseChange s (Fv v)) (localCompletedOrder Λ v) 1
local notation "U₁" s:max v:max Λ:max => SetLike.coe (K₁ s v Λ)

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (Fv v) _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (J s v) := borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : BorelSpace (J s v) := ⟨rfl⟩
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (L s v) := borel _
attribute [local instance] finiteAdelicBorel

/-- The level-one mass of the local similitude measure in the trace normalization. -/
def localSimilitudeTraceBaseMass (Λ : Subring B) (v : V) : ℝ≥0 :=
  (σ.localSimilitudeTraceHaar v (U₁ σ v Λ)).toNNReal

theorem localSimilitudeTraceBaseMass_ne_zero (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) (v : V) :
    σ.localSimilitudeTraceBaseMass Λ v ≠ 0 := by
  have hK := σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v
  let g := σ.localSimilitudeTraceHaar v
  let : g.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  exact ENNReal.toNNReal_ne_zero.mpr
    ⟨(hK.2.measure_pos g ⟨1, (K₁ σ v Λ).one_mem⟩).ne', hK.1.measure_lt_top.ne⟩

/-- The trace-normalized local base masses of a hermitian twist agree away
from finitely many places. -/
theorem eventually_localSimilitudeTraceBaseMass_eq_hermitianTwist
    (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : V in cofinite,
      (σ.hermitianTwist h hh).localSimilitudeTraceBaseMass Λ v =
        σ.localSimilitudeTraceBaseMass Λ v := by
  let τ := σ.hermitianTwist h hh
  filter_upwards [
    σ.cofiniteHermitianTwistIntertwiner_eventually hσ h hh Λ hfg hspan,
    σ.eventually_measure_localOrderLieLattice_eq_one σ.localLieTraceHaar
      σ.localLieTraceHaar_spec Λ hfg hspan (N := 1) one_ne_zero,
    τ.eventually_measure_localOrderLieLattice_eq_one τ.localLieTraceHaar
      τ.localLieTraceHaar_spec Λ hfg hspan (N := 1) one_ne_zero] with v hv hσv hτv
  let : (σ.localSimilitudeTraceHaar v).IsHaarMeasure :=
    (σ.localSimilitudeTraceHaar_spec v).1
  let : (τ.localSimilitudeTraceHaar v).IsHaarMeasure :=
    (τ.localSimilitudeTraceHaar_spec v).1
  let : (σ.localLieTraceHaar v).IsAddHaarMeasure := (σ.localLieTraceHaar_spec v).1
  let : (τ.localLieTraceHaar v).IsAddHaarMeasure := (τ.localLieTraceHaar_spec v).1
  have hcross := localCongruenceVolume_cross_eq_of_orderIntertwiner τ σ v Λ hfg hspan
    (σ.cofiniteHermitianTwistIntertwiner hσ h hh v) hv.1 hv.2
    (τ.localSimilitudeTraceHaar_spec v).2 (σ.localSimilitudeTraceHaar_spec v).2
    (N := 1) one_ne_zero
  rw [hσv, hτv, mul_one, mul_one] at hcross
  exact congrArg ENNReal.toNNReal hcross

omit [Nontrivial B] [IsSimpleRing B] in
private def slicePointsProdEquiv : (σ.realSlice × σ.FiniteAdelicPoints) ≃ₜ* σ.SlicePoints :=
  ContinuousMulEquiv.refl _

omit [Nontrivial B] [IsSimpleRing B] in
/-- The product of real and finite Haar measures is a slice Haar product. -/
theorem isSliceProductHaar_prod (a : Measure σ.realSlice) (b : Measure σ.FiniteAdelicPoints)
    (ha : a.IsHaarMeasure) (hb : b.IsHaarMeasure) :
    σ.IsSliceProductHaar a b (σ.sliceProductMeasure a b) := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    Shimura.KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  let : LocallyCompactSpace σ.FiniteAdelicPoints := by
    let : T2Space (FiniteAdeles ℚ) := Shimura.t2Space_finiteAdeles ℚ
    let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
    exact σ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩
  let : a.IsHaarMeasure := ha
  let : b.IsHaarMeasure := hb
  let e := σ.slicePointsProdEquiv
  refine ⟨ha, hb, e.isHaarMeasure_map (a.prod b), ?_⟩
  intro S T hS hT
  let R : Set σ.SlicePoints := S ×ˢ T
  have hpre : e ⁻¹' R = S ×ˢ T := rfl
  have hrect : MeasurableSet R :=
    e.toHomeomorph.toMeasurableEquiv.measurableSet_preimage.mp (hpre.symm ▸ hS.prod hT)
  have he : Measurable (e : _ → σ.SlicePoints) := e.continuous.measurable
  change ((a.prod b).map (e : _ → σ.SlicePoints)) R = _
  rw [Measure.map_apply he hrect, hpre, Measure.prod_prod]

set_option maxHeartbeats 850000 in
/-- The inverse base masses of the original group give common convergence factors
for a trace-compatible choice of slice measures. -/
theorem exists_traceCompatible_localTraceProducts
    (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h)
    (Λ : Subring B) (hΛ : σ.IsStableOrder Λ) :
    let τ := σ.hermitianTwist h hh
    let factor := fun v => (σ.localSimilitudeTraceBaseMass Λ v)⁻¹
    ∃ (μ : Measure σ.FiniteAdelicPoints) (ν : Measure τ.FiniteAdelicPoints),
      σ.IsCongruenceTamagawaFiniteProduct Λ σ.localSimilitudeTraceHaar factor 1 μ ∧
      τ.IsCongruenceTamagawaFiniteProduct Λ τ.localSimilitudeTraceHaar factor 1 ν ∧
      (σ.sliceProductMeasure σ.realSliceTraceHaar μ).IsHaarMeasure ∧
      (τ.sliceProductMeasure τ.realSliceTraceHaar ν).IsHaarMeasure ∧
      AreTraceCompatible σ τ (σ.sliceProductMeasure σ.realSliceTraceHaar μ)
        (τ.sliceProductMeasure τ.realSliceTraceHaar ν) := by
  classical
  intro τ factor
  have hσnz := σ.localSimilitudeTraceBaseMass_ne_zero Λ hΛ.fg hΛ.span
  have hτnz := τ.localSimilitudeTraceBaseMass_ne_zero Λ hΛ.fg hΛ.span
  have hone (v : V) : factor v * σ.localSimilitudeTraceBaseMass Λ v = 1 :=
    inv_mul_cancel₀ (hσnz v)
  have hprod : HasProd (fun v => factor v * σ.localSimilitudeTraceBaseMass Λ v) 1 :=
    (funext hone).symm ▸ hasProd_one
  let f (v : V) := factor v * τ.localSimilitudeTraceBaseMass Λ v
  have hcof : ∀ᶠ v in cofinite, f v = 1 := by
    filter_upwards [σ.eventually_localSimilitudeTraceBaseMass_eq_hermitianTwist
      hσ h hh Λ hΛ.fg hΛ.span] with v hv
    exact (congrArg (factor v * ·) hv).trans (hone v)
  have hfin : (mulSupport f).Finite := eventually_cofinite.mp hcof
  let s := hfin.toFinset
  have hprod' : HasProd f (∏ v ∈ s, f v) :=
    hasProd_prod_of_ne_finset_one fun v hv =>
      notMem_mulSupport.mp fun hmem => hv (hfin.mem_toFinset.mpr hmem)
  have hpos : 0 < ∏ v ∈ s, f v := pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun v _ => mul_ne_zero (inv_ne_zero (hσnz v)) (hτnz v))
  obtain ⟨μ, hμ, hpμ⟩ := σ.exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base
    Λ hΛ.fg hΛ.span σ.localSimilitudeTraceHaar (fun v => (σ.localSimilitudeTraceHaar_spec v).1)
    factor 1 one_pos 1 one_pos hprod
  obtain ⟨ν, hν, hpν⟩ := τ.exists_isCongruenceTamagawaFiniteProduct_of_hasProd_base
    Λ hΛ.fg hΛ.span τ.localSimilitudeTraceHaar (fun v => (τ.localSimilitudeTraceHaar_spec v).1)
    factor 1 one_pos _ hpos hprod'
  have hm := σ.isSliceProductHaar_prod σ.realSliceTraceHaar μ σ.realSliceTraceHaar_spec.1 hμ
  have hn := τ.isSliceProductHaar_prod τ.realSliceTraceHaar ν τ.realSliceTraceHaar_spec.1 hν
  exact ⟨μ, ν, hpμ, hpν, hm.haar, hn.haar,
    σ.areTraceCompatible_of_localTraceProducts hσ h hh hΛ hpμ hpν hm hn⟩

end Langlands.Shimura.AlgebraInvolution
