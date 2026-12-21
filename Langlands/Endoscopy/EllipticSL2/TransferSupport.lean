import Langlands.Endoscopy.EllipticSL2.Regularity

/-! # Discriminant support and extension by zero for elliptic transfer -/

noncomputable section

open scoped MatrixGroups Topology
open Filter MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} {z : Torus d}

/-- The discriminant of the characteristic polynomial of an element of SL₂. -/
def traceDiscriminant (δ : SL(2, F)) : F := δ.val.trace ^ 2 - 4

theorem traceDiscriminant_continuous : Continuous (traceDiscriminant (F := F)) := by
  unfold traceDiscriminant
  simp only [Matrix.trace_fin_two]
  fun_prop

theorem traceDiscriminant_conj (δ x : SL(2, F)) :
    traceDiscriminant (x⁻¹ * δ * x) = traceDiscriminant δ := by
  unfold traceDiscriminant
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

theorem traceDiscriminant_orbitRep (z : Torus d) (u : Fˣ) (i : Bool) :
    traceDiscriminant (orbitRep z u i) = torusDiscriminant z := by
  rw [traceDiscriminant, orbitRep_trace, trace_embed, torusDiscriminant]
  have e := norm_one z
  rw [QuadraticAlgebra.norm_def] at e
  linear_combination 4 * e

variable [MeasurableSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) (dt : Measure (Torus d)) {f : SL(2, F) → ℂ}
  {v : AbsoluteValue F ℝ} (L : ℂ) (t : Fˣ) {u : Fˣ}

theorem groupOrbit_eq_zero_of_discriminant {δ : SL(2, F)}
    (h : traceDiscriminant δ ∉ traceDiscriminant '' tsupport f) : groupOrbit μ f δ = 0 := by
  have he : (fun x => f (x⁻¹ * δ * x)) = (0 : SL(2, F) → ℂ) := by
    funext x
    exact image_eq_zero_of_notMem_tsupport fun hx => h ⟨_, hx, traceDiscriminant_conj δ x⟩
  rw [groupOrbit, he]
  exact integral_zero _ _

variable [Fact (¬ IsSquare d)]

theorem tsupport_regularTransfer_subset (v : AbsoluteValue F ℝ) (u : Fˣ)
    (hc : HasCompactSupport f) :
    tsupport (regularTransfer (d := d) μ dt f v L t u) ⊆
      torusDiscriminant ⁻¹' (traceDiscriminant '' tsupport f) := by
  refine closure_minimal ?_ ((hc.image traceDiscriminant_continuous).isClosed.preimage
    (torusDiscriminant_continuous d))
  intro w hw
  by_contra h
  have hz (i : Bool) : groupOrbit μ f (orbitRep w u i) = 0 := by
    apply groupOrbit_eq_zero_of_discriminant
    rw [traceDiscriminant_orbitRep]
    exact h
  apply hw
  simp [regularTransfer, hz]

theorem regularTransfer_zero_near_singular (v : AbsoluteValue F ℝ) (u : Fˣ)
    (hc : HasCompactSupport f) (hs : ∀ δ ∈ tsupport f, δ.val.trace ^ 2 ≠ 4)
    (hz : z.val.val.im = 0) : regularTransfer μ dt f v L t u =ᶠ[𝓝 z] 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro h
  obtain ⟨δ, hδ, he⟩ := tsupport_regularTransfer_subset μ dt L t v u hc h
  apply hs δ hδ
  exact sub_eq_zero.mp (by simpa [traceDiscriminant, torusDiscriminant, hz] using he)

variable [ProperSpace F] [CharZero F]

theorem regularTransfer_continuous [BorelSpace (SL(2, F))] [IsFiniteMeasureOnCompacts μ]
    (hv : Continuous v) (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : ∀ δ ∈ tsupport f, δ.val.trace ^ 2 ≠ 4) :
    Continuous (regularTransfer μ dt f v L t u) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  by_cases hw : w.val.val.im = 0
  · exact (continuousAt_const (y := (0 : ℂ))).congr
      (regularTransfer_zero_near_singular μ dt L t v u hc hs hw).symm
  · exact regularTransfer_continuousAt μ dt L t hv hl hu hw hf hc

theorem regularTransfer_locallyConstant (hv : Continuous v) (hna : IsNonarchimedean v)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) (hs : ∀ δ ∈ tsupport f, δ.val.trace ^ 2 ≠ 4) :
    IsLocallyConstant (regularTransfer μ dt f v L t u) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun w => ?_
  by_cases hw : w.val.val.im = 0
  · have he := regularTransfer_zero_near_singular μ dt L t v u hc hs hw
    filter_upwards [he] with y hy
    exact hy.trans he.eq_of_nhds.symm
  · exact regularTransfer_eventually_eq μ dt L t hv hna hl hu hw hf hc

end Langlands.Endoscopy.EllipticSL2
