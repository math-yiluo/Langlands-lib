import Langlands.Global.OrbitRectangleScale

/-! # One scale for all measurable orbit rectangles -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [Group K] [MeasurableSpace H] [MeasurableSpace K]
    [MeasurableSpace X] (j : K →* H) (p : H → X) (μ : Measure H) (κ : Measure K) (ξ : Measure X)

/-- A scale realized on a finite positive rectangle and valid on every
rectangle with measurable ambient and base sides. -/
structure HasUniformOrbitScale (r : ℝ≥0∞) : Prop where
  witness : HasOrbitRectangleScale j p μ κ ξ r
  mass : ∀ {R : Set H} {D : Set K} {O : Set X}, IsOrbitRectangle j p R D O →
    MeasurableSet R → MeasurableSet O → κ D * ξ O = μ R * r

section Section
variable [MeasurableMul₂ H] [MeasurableInv H] [MeasurableMul K]
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [SFinite κ] [κ.IsMulRightInvariant] [SFinite ξ]

/-- The pushforward of the stabilizer and base measures is right invariant.
Its normalization on a single rectangle determines it on the whole group. -/
theorem HasOrbitRectangleScale.uniform {r : ℝ≥0∞}
    (h : HasOrbitRectangleScale j p μ κ ξ r) (hj : Measurable j)
    (c : X → H) (hc : IsInvariantOrbitSection j ξ p c) :
    HasUniformOrbitScale j p μ κ ξ r := by
  let F := fun z : K × X => j z.1 * c z.2
  let ν := (κ.prod ξ).map F
  have hF : Measurable F := (hj.comp measurable_fst).mul (hc.2.1.comp measurable_snd)
  have : ν.IsMulRightInvariant := hc.rightInvariant j κ ξ p c hj
  have hν {R : Set H} {D : Set K} {O : Set X} (hq : IsOrbitRectangle j p R D O)
      (hR : MeasurableSet R) (hO : MeasurableSet O) : ν R = κ D * ξ O := by
    rw [show ν = _ from rfl,Measure.map_apply hF hR]
    exact hq.product_mass j p R D O κ ξ hj hR hO c hc
  refine ⟨h,?_⟩
  obtain ⟨hr₀,hr₁,R,D,O,hq,hR,hO,h₀,h₁,he⟩ := h
  have heq : ν = r • μ := by
    apply eq_biinvariant_of_rightInvariant (r • μ) ν hR
    · rw [Measure.smul_apply,smul_eq_mul]
      exact mul_ne_zero hr₀ h₀
    · rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top hr₁ h₁
    · rw [hν hq hR hO,he,Measure.smul_apply,smul_eq_mul,mul_comm]
  intro R' D' O' hq' hR' hO'
  rw [← hν hq' hR' hO',heq,Measure.smul_apply,smul_eq_mul,mul_comm]

end Section

variable [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    [TopologicalSpace K] [LocallyCompactSpace K] [SigmaCompactSpace K] [MeasurableMul K]
    [OpensMeasurableSpace K]
    [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts κ] [IsFiniteMeasureOnCompacts ξ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [κ.IsMulRightInvariant] [SFinite ξ]

/-- On a conull orbit with invariant base measure, compact exhaustion
produces a normalizing rectangle and hence a uniform scale. -/
theorem exists_uniformOrbitScale (hμ : μ ≠ 0) (hκ : κ ≠ 0) (hξ : ξ ≠ 0)
    (hj : Continuous j) (hi : Function.Injective j) (hp : Continuous p)
    (hr : ∀ᵐ x ∂ξ, x ∈ range p) (hfix : ∀ k y, p (j k * y) = p y)
    (hfib : ∀ y z, p y = p z → ∃ k, y = j k * z)
    (ht : ∀ g, ∃ T : X → X, MeasurePreserving T ξ ξ ∧ ∀ y, p (y * g) = T (p y)) :
    ∃ r, HasUniformOrbitScale j p μ κ ξ r := by
  obtain ⟨R,D,O,hq,hR,hO,h₀,h₁,h₂,h₃⟩ := exists_positive_orbitRectangle j p μ κ ξ
    hμ hκ hξ hj hi hp hr hfix hfib
  obtain ⟨c,hc,hpc⟩ := exists_measurable_orbit_section p hp
  have hsec : IsInvariantOrbitSection j ξ p c :=
    ⟨hp.measurable,hc,hr.mono hpc,hfix,hfib,ht⟩
  have h := hq.hasScale (κ := κ) (ξ := ξ) hR hO h₀ h₁ h₂ h₃
  exact ⟨_,h.uniform j p μ κ ξ hj.measurable c hsec⟩

end Langlands.Global.WeilSiegel
