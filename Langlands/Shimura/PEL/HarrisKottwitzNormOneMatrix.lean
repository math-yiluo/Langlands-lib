import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbertDerivative

/-! # The topological group chart for the Harris norm-one slice -/

noncomputable section

open NumberField Algebra
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "σR" => (σ).baseChange ℝ
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥((σm).unitary)
local notation "Kc" => harrisUnitaryCompact n I d

/-- The norm-one group chart commutes with the inclusions into the similitude groups. -/
theorem harrisNormOneGroupChart_inclusion (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (g : G₁) :
    (σm).unitaryInclusion (harrisNormOneGroupChart D C hr g) =
      harrisRealChartHomeomorph D C g.val := by
  have hg : g.val ∈ (σR).multiplier.ker :=
    D.normOne_eq_multiplierKer C hr ▸ g.property
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (1 : ℝˣ) =
    (σm).multiplier (C.realSimilitudesEquiv D.totallyRealBasis g.val)
  have hν : (σR).multiplier g.val = 1 := hg
  exact ((C.realSimilitudesEquiv_multiplier D.totallyRealBasis g.val).trans hν).symm

/-- The norm-one group chart as an isomorphism of topological groups. -/
def harrisNormOneMatrixChart (hr : 3 ≤ n ∨ ∃ i, i ≠ d) : G₁ ≃ₜ* U where
  toMulEquiv := harrisNormOneGroupChart D C hr
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g : G₁ => (harrisRealChartHomeomorph D C g.val).val.1)
    exact continuous_fst.comp (continuous_subtype_val.comp
      ((harrisRealChartHomeomorph D C).continuous.comp continuous_subtype_val))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    have h (g : U) : ((harrisNormOneGroupChart D C hr).symm g).val =
        (harrisRealChartHomeomorph D C).symm ((σm).unitaryInclusion g) := by
      apply (harrisRealChartHomeomorph D C).injective
      rw [ContinuousMulEquiv.apply_symm_apply, ← harrisNormOneGroupChart_inclusion D C hr,
        MulEquiv.apply_symm_apply]
    change Continuous (fun g : U => ((harrisNormOneGroupChart D C hr).symm g).val)
    simp_rw [h]
    exact (harrisRealChartHomeomorph D C).symm.continuous.comp continuous_unitaryInclusion

@[simp] theorem harrisNormOneMatrixChart_compact
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (k : Kc) :
    harrisNormOneMatrixChart D C hr (harrisNormOneCompactHom D C k) = k.val := by
  apply Subtype.ext
  have hk : (harrisRealChartHomeomorph D C (harrisNormOneCompactHom D C k).val) =
      (σm).unitaryInclusion k.val := by
    change C.realSimilitudesEquiv D.totallyRealBasis
      ((harrisNormOnePairInclusion D C).groupHom k).val = (σm).unitaryInclusion k.val
    exact congrArg Subtype.val
      ((D.archimedeanCentralizerChartEquiv C).apply_symm_apply
        (harrisUnitaryCompactInclusion n I d k))
  exact congrArg (fun g : HarrisRealGroup n I d => g.val.1)
    ((harrisNormOneGroupChart_inclusion D C hr (harrisNormOneCompactHom D C k)).trans hk)

/-- The group chart on the norm-one slice is bicontinuous and respects both inclusions. -/
def HarrisNormOneMatrixChartStatement (hr : 3 ≤ n ∨ ∃ i, i ≠ d) : Prop :=
  ∃ e : G₁ ≃ₜ* U, e.toMulEquiv = harrisNormOneGroupChart D C hr ∧
    (∀ g : G₁, (σm).unitaryInclusion (e g) = harrisRealChartHomeomorph D C g.val) ∧
    ∀ k : Kc, e (harrisNormOneCompactHom D C k) = k.val

theorem harrisNormOneMatrixChart_statement (hr : 3 ≤ n ∨ ∃ i, i ≠ d) :
    HarrisNormOneMatrixChartStatement D C hr :=
  ⟨harrisNormOneMatrixChart D C hr, rfl, harrisNormOneGroupChart_inclusion D C hr,
    harrisNormOneMatrixChart_compact D C hr⟩

end Langlands.Shimura.KottwitzReal
