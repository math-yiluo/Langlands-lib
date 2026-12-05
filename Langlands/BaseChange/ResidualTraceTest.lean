import Langlands.LocalField.IntegralMatrixReduction
import Langlands.Representation.Conductor.Congruence

/-!
# A residual trace test function on `GL_n`

The function equal to `χ (res (ϖ⁻¹ (tr x - tr γ₀)))` on `γ₀ + 𝔭 M_n(𝒪)` and to `0` elsewhere,
for a field `F` with a valuation. The topological results assume that `F` is a nonarchimedean
local field; compact support also assumes `n` positive and `γ₀` integral with invertible
reduction. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.ResidualTrace

open ValuativeRel Matrix AffineGeneric IntegralMatrixReduction Filter Topology

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ}

local notation "v" => ValuativeRel.valuation F

/-- The residual neighbourhood `γ₀ + 𝔭 M_n(𝒪)`, as a subset of `GL_n(F)`. -/
def residualNbhd (γ₀ : Matrix (Fin n) (Fin n) F) : Set (GeneralLinear n F) :=
  {x | IsSmallMatrix ((x : Matrix (Fin n) (Fin n) F) - γ₀)}

/-- The residue of `ϖ⁻¹ (tr x - tr γ₀)`. -/
def tracePhase (γ₀ : Matrix (Fin n) (Fin n) F) (ϖ : Fˣ) (x : Matrix (Fin n) (Fin n) F) :
    Residue F :=
  resOf ((ϖ : F)⁻¹ * (x.trace - γ₀.trace))

/-- The test function equal to `χ (tracePhase γ₀ ϖ x)` on `residualNbhd γ₀` and to `0` off it. -/
def testFunction (γ₀ : Matrix (Fin n) (Fin n) F) (ϖ : Fˣ) (χ : AddChar (Residue F) ℂ) :
    GeneralLinear n F → ℂ :=
  (residualNbhd γ₀).indicator fun x => χ (tracePhase γ₀ ϖ (x : Matrix (Fin n) (Fin n) F))

variable {γ₀ : Matrix (Fin n) (Fin n) F} (ϖ : Fˣ) (χ : AddChar (Residue F) ℂ)

theorem testFunction_of_mem {x : GeneralLinear n F} (hx : x ∈ residualNbhd γ₀) :
    testFunction γ₀ ϖ χ x = χ (tracePhase γ₀ ϖ (x : Matrix (Fin n) (Fin n) F)) :=
  Set.indicator_of_mem hx _

theorem testFunction_of_not_mem {x : GeneralLinear n F} (hx : x ∉ residualNbhd γ₀) :
    testFunction γ₀ ϖ χ x = 0 :=
  Set.indicator_of_notMem hx _

theorem addChar_ne_zero (a : Residue F) : χ a ≠ 0 := by
  intro h
  have := AddChar.map_add_eq_mul χ a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

theorem testFunction_ne_zero {x : GeneralLinear n F} (hx : x ∈ residualNbhd γ₀) :
    testFunction γ₀ ϖ χ x ≠ 0 := by
  rw [testFunction_of_mem ϖ χ hx]
  exact addChar_ne_zero χ _

/-- On the residual neighbourhood, the test function depends only on the trace. -/
theorem testFunction_eq_of_trace_eq {x y : GeneralLinear n F} (hx : x ∈ residualNbhd γ₀)
    (hy : y ∈ residualNbhd γ₀)
    (h : (x : Matrix (Fin n) (Fin n) F).trace = (y : Matrix (Fin n) (Fin n) F).trace) :
    testFunction γ₀ ϖ χ x = testFunction γ₀ ϖ χ y := by
  rw [testFunction_of_mem ϖ χ hx, testFunction_of_mem ϖ χ hy, tracePhase, tracePhase, h]

variable {ϖ}

theorem isIntegralMatrix_of_mem (hγ₀ : IsIntegralMatrix γ₀) {x : GeneralLinear n F}
    (hx : x ∈ residualNbhd γ₀) : IsIntegralMatrix (x : Matrix (Fin n) (Fin n) F) :=
  IsIntegralMatrix.of_small_sub hx hγ₀

theorem reduce_of_mem (hγ₀ : IsIntegralMatrix γ₀) {x : GeneralLinear n F}
    (hx : x ∈ residualNbhd γ₀) : reduce (x : Matrix (Fin n) (Fin n) F) = reduce γ₀ :=
  reduce_eq_of_small_sub hx hγ₀

theorem isIntegralMatrix_inv_of_mem (hγ₀ : IsIntegralMatrix γ₀) (hdet : (reduce γ₀).det ≠ 0)
    {x : GeneralLinear n F} (hx : x ∈ residualNbhd γ₀) :
    IsIntegralMatrix ((x⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
  rw [Matrix.coe_units_inv]
  exact isIntegralMatrix_inv (isIntegralMatrix_of_mem hγ₀ hx) (by rwa [reduce_of_mem hγ₀ hx])

/-- For integral `γ₀`, left multiplication by `a` with `a - 1` small maps the residual
neighbourhood of `γ₀` into itself. -/
theorem mul_mem_residualNbhd {a z : GeneralLinear n F} (hγ₀ : IsIntegralMatrix γ₀)
    (ha1 : IsSmallMatrix ((a : Matrix (Fin n) (Fin n) F) - 1))
    (hz : z ∈ residualNbhd γ₀) : a * z ∈ residualNbhd γ₀ := by
  have hzi := isIntegralMatrix_of_mem hγ₀ hz
  have he : ((a * z : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) - γ₀ =
      ((a : Matrix (Fin n) (Fin n) F) - 1) * (z : Matrix (Fin n) (Fin n) F) +
        ((z : Matrix (Fin n) (Fin n) F) - γ₀) := by
    rw [Units.val_mul, sub_mul, one_mul]
    abel
  change IsSmallMatrix _
  rw [he]
  exact (ha1.mul_integral hzi).add hz

theorem isSmallMatrix_inv_sub_one {a : GeneralLinear n F}
    (hai : IsIntegralMatrix ((a⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    (ha1 : IsSmallMatrix ((a : Matrix (Fin n) (Fin n) F) - 1)) :
    IsSmallMatrix (((a⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) - 1) := by
  have he : ((a⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) - 1 =
      -(((a⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
        ((a : Matrix (Fin n) (Fin n) F) - 1)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    abel
  rw [he]
  exact (hai.mul_small ha1).neg

variable (ϖ)

/-- For integral `γ₀` and a uniformizer `ϖ`, if `a - 1` and `z - γ₀` are small, then the phase
of `a * z` is `resOf (ϖ⁻¹ tr((a - 1) γ₀))` plus the phase of `z`. -/
theorem tracePhase_mul (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hγ₀ : IsIntegralMatrix γ₀) {a z : Matrix (Fin n) (Fin n) F}
    (ha1 : IsSmallMatrix (a - 1)) (hz : IsSmallMatrix (z - γ₀)) :
    tracePhase γ₀ ϖ (a * z) =
      resOf ((ϖ : F)⁻¹ * ((a - 1) * γ₀).trace) + tracePhase γ₀ ϖ z := by
  have he : (a * z).trace - γ₀.trace =
      ((a - 1) * γ₀).trace + (z - γ₀).trace + ((a - 1) * (z - γ₀)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.trace_add, ← Matrix.trace_add]
    congr 1
    noncomm_ring
  have h1 : v ((ϖ : F)⁻¹ * ((a - 1) * γ₀).trace) ≤ 1 :=
    val_inv_mul_le_one hϖ (ha1.mul_integral hγ₀).trace
  have h2 : v ((ϖ : F)⁻¹ * (z - γ₀).trace) ≤ 1 := val_inv_mul_le_one hϖ hz.trace
  have hint : IsIntegralMatrix ((ϖ : F)⁻¹ • (a - 1)) := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact val_inv_mul_le_one hϖ (ha1 i j)
  have h3 : v ((ϖ : F)⁻¹ * ((a - 1) * (z - γ₀)).trace) < 1 := by
    have : (ϖ : F)⁻¹ * ((a - 1) * (z - γ₀)).trace = (((ϖ : F)⁻¹ • (a - 1)) * (z - γ₀)).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [this]
    exact (hint.mul_small hz).trace
  unfold tracePhase
  rw [he, mul_add, mul_add, resOf_add_of_lt_one ((Valuation.map_add _ _ _).trans (max_le h1 h2)) h3,
    resOf_add h1 h2, Matrix.trace_sub]

/-- **Left translation by an element `a ≡ 1`.** For integral `γ₀`, a uniformizer `ϖ` and `a`
with `a - 1` small and `a⁻¹` integral, `f (a * z) = χ (resOf (ϖ⁻¹ tr((a - 1) γ₀))) * f z` for
every `z`, where `f = testFunction γ₀ ϖ χ`. -/
theorem testFunction_mul_left (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hγ₀ : IsIntegralMatrix γ₀) {a : GeneralLinear n F}
    (hai : IsIntegralMatrix ((a⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    (ha1 : IsSmallMatrix ((a : Matrix (Fin n) (Fin n) F) - 1)) (z : GeneralLinear n F) :
    testFunction γ₀ ϖ χ (a * z) =
      χ (resOf ((ϖ : F)⁻¹ * (((a : Matrix (Fin n) (Fin n) F) - 1) * γ₀).trace)) *
        testFunction γ₀ ϖ χ z := by
  by_cases hz : z ∈ residualNbhd γ₀
  · rw [testFunction_of_mem ϖ χ (mul_mem_residualNbhd hγ₀ ha1 hz), testFunction_of_mem ϖ χ hz,
      Units.val_mul, tracePhase_mul ϖ hϖ hγ₀ ha1 hz, AddChar.map_add_eq_mul]
  · have haz : a * z ∉ residualNbhd γ₀ := fun h => by
      have := mul_mem_residualNbhd hγ₀ (isSmallMatrix_inv_sub_one hai ha1) h
      rw [inv_mul_cancel_left] at this
      exact hz this
    rw [testFunction_of_not_mem ϖ χ hz, testFunction_of_not_mem ϖ χ haz, mul_zero]

section Topology

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem eventually_entries_close (x : GeneralLinear n F) :
    ∀ᶠ y : GeneralLinear n F in 𝓝 x, ∀ i j, v ((y : Matrix (Fin n) (Fin n) F) i j -
      (x : Matrix (Fin n) (Fin n) F) i j) < 1 := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  exact ((GeneralLinear.entry i j).continuous.tendsto x).eventually
    (setOf_val_sub_lt_one_mem_nhds (x i j))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_residualNbhd_iff_of_close {x y : GeneralLinear n F}
    (h : ∀ i j, v ((y : Matrix (Fin n) (Fin n) F) i j - (x : Matrix (Fin n) (Fin n) F) i j) < 1) :
    y ∈ residualNbhd γ₀ ↔ x ∈ residualNbhd γ₀ := by
  constructor
  · intro hy i j
    have he : ((x : Matrix (Fin n) (Fin n) F) - γ₀) i j =
        ((y : Matrix (Fin n) (Fin n) F) - γ₀) i j - ((y : Matrix (Fin n) (Fin n) F) i j -
          (x : Matrix (Fin n) (Fin n) F) i j) := by
      simp only [Matrix.sub_apply]; ring
    rw [he]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hy i j) (h i j))
  · intro hx i j
    have he : ((y : Matrix (Fin n) (Fin n) F) - γ₀) i j =
        ((x : Matrix (Fin n) (Fin n) F) - γ₀) i j + ((y : Matrix (Fin n) (Fin n) F) i j -
          (x : Matrix (Fin n) (Fin n) F) i j) := by
      simp only [Matrix.sub_apply]; ring
    rw [he]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hx i j) (h i j))

theorem isOpen_residualNbhd : IsOpen (residualNbhd γ₀) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [eventually_entries_close x] with y hy
  exact (mem_residualNbhd_iff_of_close hy).2 hx

theorem continuous_trace :
    Continuous fun x : GeneralLinear n F => (x : Matrix (Fin n) (Fin n) F).trace := by
  unfold Matrix.trace
  exact continuous_finsetSum _ fun i _ => (GeneralLinear.entry i i).continuous

theorem isLocallyConstant_testFunction : IsLocallyConstant (testFunction γ₀ ϖ χ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : GeneralLinear n F =>
      (ϖ : F)⁻¹ * ((y : Matrix (Fin n) (Fin n) F).trace - γ₀.trace) :=
    continuous_const.mul (continuous_trace.sub continuous_const)
  filter_upwards [eventually_entries_close x, (hc.tendsto x).eventually (resOf_eventuallyEq _)]
    with y hy hres
  by_cases hx : x ∈ residualNbhd γ₀
  · have hy' := (mem_residualNbhd_iff_of_close hy).2 hx
    rw [testFunction_of_mem ϖ χ hy', testFunction_of_mem ϖ χ hx]
    exact congrArg χ hres
  · have hy' : y ∉ residualNbhd γ₀ := fun h => hx ((mem_residualNbhd_iff_of_close hy).1 h)
    rw [testFunction_of_not_mem ϖ χ hy', testFunction_of_not_mem ϖ χ hx]

variable {m : ℕ}

theorem residualNbhd_subset_integralSubgroup {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hdet : (reduce γ₀).det ≠ 0) :
    residualNbhd γ₀ ⊆ (Conductor.levelOpenSubgroup F m 0 : Set (GeneralLinear (m + 1) F)) := by
  intro x hx
  change x ∈ Conductor.levelSubgroup F m 0
  rw [Conductor.levelSubgroup_zero, Conductor.mem_integralSubgroup]
  exact ⟨isIntegralMatrix_of_mem hγ₀ hx, isIntegralMatrix_inv_of_mem hγ₀ hdet hx⟩

theorem hasCompactSupport_testFunction {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hdet : (reduce γ₀).det ≠ 0) :
    HasCompactSupport (testFunction γ₀ ϖ χ) :=
  HasCompactSupport.intro' (Conductor.isCompact_levelOpenSubgroup F m 0)
    (Conductor.levelOpenSubgroup F m 0).isClosed
    fun _ hx => testFunction_of_not_mem ϖ χ fun h =>
      hx (residualNbhd_subset_integralSubgroup hγ₀ hdet h)

end Topology

end Langlands.BaseChange.ResidualTrace
