import Langlands.Representation.RealReductive.UnitaryLieBoostTraceHaar
import Langlands.Shimura.Unitary.UnitaryLastRowVolume

/-!
# The total trace volume of the compact unitary group

The last-row recurrence and the mass one of the point \(U(0)\) give
the product of the rank increments.
-/

open Filter Matrix MeasureTheory Metric Set
open Langlands.LinearLieGroup Langlands.Shimura
open scoped Matrix.Norms.L2Operator Topology

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

local notation "U" k:max => signatureUnitary k k
local notation "K" k:max => Matrix.unitaryGroup (Fin k) ℂ
local notation "V" k:max =>
  skewCommutant (signatureAdjoint k k) (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "expModel" k:max => isExpLieAlgebra_signatureUnitary k k

private local instance (k : ℕ) : MeasurableSpace (U k) := borel _
private local instance (k : ℕ) : BorelSpace (U k) := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (K k) := borel _
private local instance (k : ℕ) : BorelSpace (K k) := ⟨rfl⟩

/-- The product of successive last-row volume factors for \(U(k)\). -/
def unitaryCompactTraceVolume (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (2 * Real.pi) ^ (j + 1) / (j.factorial : ℝ)

private theorem measureReal_definiteSignatureTraceHaar_zero :
    (definiteSignatureTraceHaar 0).real univ = 1 := by
  let b : Module.Basis (Fin 0) ℝ (V 0) := Module.Basis.empty _
  have h := (hasExponentialDensity_definiteSignatureTraceHaar 0).tendsto_basis (expModel 0) b
  simp only [pow_zero, div_one, det_isEmpty, abs_one, Real.sqrt_one, mul_one] at h
  have hconst : Tendsto (fun ε : ℝ => (definiteSignatureTraceHaar 0).real
      ((expModel 0).exponentialBox b ε)) (𝓝[>] 0)
      (𝓝 ((definiteSignatureTraceHaar 0).real univ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hbox : (expModel 0).exponentialBox b ε = univ := by
      rw [IsExpLieAlgebra.exponentialBox, ball_eq_singleton_of_subsingleton hε, Set.image_singleton]
      ext g
      simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [hbox]
  exact tendsto_nhds_unique hconst h

theorem measureReal_definiteSignatureTraceHaar_univ (k : ℕ) :
    (definiteSignatureTraceHaar k).real univ = unitaryCompactTraceVolume k := by
  induction k with
  | zero =>
      simpa [unitaryCompactTraceVolume] using measureReal_definiteSignatureTraceHaar_zero
  | succ k ih =>
      rw [measureReal_definiteSignature_succ (definiteSignatureTraceHaar k)
        (definiteSignatureTraceHaar (k + 1)) (hasExponentialDensity_definiteSignatureTraceHaar k)
        (hasExponentialDensity_definiteSignatureTraceHaar (k + 1)), ih]
      simp only [unitaryCompactTraceVolume, Finset.prod_range_succ]

/-- The same compact trace volume after passing to matrix unitary groups. -/
theorem measureReal_unitaryCompactTraceHaar_univ (k : ℕ) :
    (unitaryCompactTraceHaar k).real univ = unitaryCompactTraceVolume k := by
  have he : Measurable (definiteSignatureUnitaryEquiv k) :=
    (definiteSignatureUnitaryEquiv k).continuous.measurable
  rw [unitaryCompactTraceHaar, measureReal_def,
    Measure.map_apply he MeasurableSet.univ,
    Set.preimage_univ, ← measureReal_def, measureReal_definiteSignatureTraceHaar_univ]

end

end Langlands.RealReductive
