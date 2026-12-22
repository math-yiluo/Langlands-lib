import Langlands.Global.HermitianTubeVolume
import Langlands.Global.UniformOrbitScale
import Langlands.Global.OrbitProductChart

/-! # Tube volumes from real orbit charts and a fixed finite rectangle -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal
namespace Langlands.Global.WeilSiegel

variable {E P H K X : Type*} [Group H] [Group K] [NormedAddCommGroup E]
    [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace X]

/-- A family of transversal parameters `k` in the stabilizer followed by a
common orbit section `w` in the ambient group. -/
def orbitTubeMap (k : E → H) (w : P → H) (z : E × P) : H := k z.1 * w z.2

private theorem measurableSet_chart_image {Y Z : Type*}
    [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {A : Set Y} (ha : IsLocallyClosed A) {f : Y → Z} (hf : Continuous f) :
    MeasurableSet (f '' A) := by
  have : LocallyCompactSpace A := ha.locallyCompactSpace
  have hs : IsSigmaCompact A := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨s,hc,he⟩ := hs.image hf
  rw [← he]
  exact MeasurableSet.iUnion (fun n => (hc n).measurableSet)

variable [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace X] [MeasurableSpace P]
    [IsTopologicalGroup H] [T2Space H] [OpensMeasurableSpace H]
    [T2Space X] [BorelSpace X]
    [T2Space P] [OpensMeasurableSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [SecondCountableTopology E] [LocallyCompactSpace E]
    {j : K →* H} {p : H → X} {k : E → H} {w : P → H}
    {μ : Measure H} {ξ : Measure X} {ν : Measure P}

/-- The projection along each tube is an injective parametrization of its
base, with the orbit measure obtained by pushing forward the parameter measure. -/
structure IsOrbitTube (j : K →* H) (p : H → X) (k : E → H) (w : P → H)
    (ξ : Measure X) (ν : Measure P) : Prop where
  cont_k : Continuous k
  cont_w : Continuous w
  invariant : ∀ z y, p (j z * y) = p y
  fixed : ∀ z y, p (k z * y) = p y
  chart : Continuous (p ∘ w)
  inj : Function.Injective (p ∘ w)
  measure : ξ = ν.map (p ∘ w)

omit [MeasurableSpace K] in
theorem IsOrbitTube.rectangle (h : IsOrbitTube j p k w ξ ν) (r : ℝ) {U : Set P}
    (hu : IsOpen U ∨ IsCompact U) :
    IsOrbitRectangle j p (chartTube (orbitTubeMap k w) U r) (j ⁻¹' (k '' ball 0 r))
      ((p ∘ w) '' U) ∧ MeasurableSet (chartTube (orbitTubeMap k w) U r) ∧
      MeasurableSet ((p ∘ w) '' U) ∧ ξ ((p ∘ w) '' U) = ν U := by
  have hl : IsLocallyClosed U := hu.elim IsOpen.isLocallyClosed fun hc => hc.isClosed.isLocallyClosed
  have hm := measurableSet_chart_image hl h.chart
  refine ⟨isOrbitRectangle_product h.invariant h.fixed h.inj.injOn,?_,hm,?_⟩
  · have hb : IsLocallyClosed (ball (0:E) r ×ˢ U) :=
      (isOpen_ball.isLocallyClosed.preimage continuous_fst).inter (hl.preimage continuous_snd)
    exact measurableSet_chart_image hb ((h.cont_k.comp continuous_fst).mul
      (h.cont_w.comp continuous_snd))
  · rw [h.measure,Measure.map_apply h.chart.measurable hm,preimage_image_eq _ h.inj]

section Product
variable {H' K' X' Y : Type*} [Group H'] [Group K'] [MeasurableSpace H'] [MeasurableSpace K']
    [MeasurableSpace X'] [MeasurableSpace Y] {l : K' →* H'} {q : H' → X'}
    {C : Set H'} {D : Set K'} {O : Set X'} {μ' : Measure H'} {ξ' : Measure X'}
    {κ : Measure (K × K')} {s u : ℝ≥0∞} {d : E → Y} {η : Measure Y} {n : ℕ} {a : ℝ}
    [SFinite μ'] [SFinite ξ'] [IsFiniteMeasureOnCompacts ν]

/-- Compute the ambient real tube volume with the mass of the fixed finite
side included in the measure. The coefficient separates the real stabilizer
asymptotic, finite stabilizer and orbit masses, and inverse rectangle scale. -/
theorem HasUniformOrbitScale.tubeVolume
    (h : HasUniformOrbitScale (j.prodMap l) (Prod.map p q) (μ.prod μ') κ (ξ.prod ξ') s)
    (ht : IsOrbitTube j p k w ξ ν) (hr : IsOrbitRectangle l q C D O)
    (hc : MeasurableSet C) (ho : MeasurableSet O) (hu : u ≠ ∞) (hf : ξ' O ≠ ∞)
    (hd : HasBallImageVolume d η n a)
    (hk : ∀ r : ℝ, κ ((j ⁻¹' (k '' ball 0 r)) ×ˢ D) = η (d '' ball 0 r) * u) :
    HasTubeVolume (orbitTubeMap k w) (μ' C • μ) ν n (a * (u * ξ' O * s⁻¹).toReal) := by
  intro U hU hUc
  have hν : ν U ≠ ∞ := ((measure_mono subset_closure).trans_lt hUc.measure_lt_top).ne
  have hs := h.witness.1
  have hs' := h.witness.2.1
  have hm (r : ℝ) : (μ' C • μ) (chartTube (orbitTubeMap k w) U r) =
      η (d '' ball 0 r) * (u * ξ' O * s⁻¹) * ν U := by
    obtain ⟨hr',hm,hb,he⟩ := ht.rectangle r hU
    have hmass := h.mass (IsOrbitRectangle.prod j p _ _ _ hr' hr) (hm.prod hc) (hb.prod ho)
    rw [hk,Measure.prod_prod,he,Measure.prod_prod] at hmass
    rw [Measure.smul_apply,smul_eq_mul,mul_comm]
    calc
      _ = _ * s * s⁻¹ := (ENNReal.mul_inv_cancel_right hs hs').symm
      _ = _ := by rw [← hmass]; ac_rfl
  constructor
  · filter_upwards [hd.1] with r hf'
    rw [hm]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hf'
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hu hf) (ENNReal.inv_ne_top.mpr hs))) hν
  · apply ((hd.2.mul_const (u * ξ' O * s⁻¹).toReal).mul_const (ν.real U)).congr'
    filter_upwards with r
    simp only [measureReal_def,hm,ENNReal.toReal_mul]
    ring
end Product
end Langlands.Global.WeilSiegel
