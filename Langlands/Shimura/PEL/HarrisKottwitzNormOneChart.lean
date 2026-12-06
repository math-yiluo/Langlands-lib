import Langlands.Shimura.PEL.HarrisKottwitzNormOneGKExtension
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # The matrix chart on the multiplier-one group -/

noncomputable section

open NumberField Algebra
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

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
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "e" => harrisRealChartHomeomorph D C
local notation "G₀" => (multiplier σ).ker
local notation "G₁" => normOne σ
local notation "U" => HarrisUnitaryGroup n I d

theorem harrisRealChart_multiplier (g : G) :
    (σm).multiplier (e g) = multiplier σ g :=
  C.realSimilitudesEquiv_multiplier D.totallyRealBasis g

/-- The chart restricts to the kernels of the real and matrix multipliers. -/
private def harrisMultiplierKernelEquiv : G₀ ≃* (σm).multiplier.ker where
  toFun g := ⟨e g.val, (harrisRealChart_multiplier D C g.val).trans g.property⟩
  invFun u := ⟨(e).symm u.val, by
    change multiplier σ ((e).symm u.val) = 1
    rw [← harrisRealChart_multiplier D C, ContinuousMulEquiv.apply_symm_apply]
    exact u.property⟩
  left_inv g := Subtype.ext ((e).symm_apply_apply g.val)
  right_inv u := Subtype.ext ((e).apply_symm_apply u.val)
  map_mul' g h := Subtype.ext (map_mul (e) g.val h.val)

/-- The multiplier-one points are topologically isomorphic to the matrix unitary group. -/
def harrisMultiplierOneChart : G₀ ≃ₜ* U where
  toMulEquiv := (harrisMultiplierKernelEquiv D C).trans (σm).unitaryEquivKernel.symm
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_fst.comp
      (continuous_subtype_val.comp ((e).continuous.comp continuous_subtype_val))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact (e).symm.continuous.comp continuous_unitaryInclusion

theorem harrisMultiplierOneChart_apply (g : G₀) :
    (σm).unitaryInclusion (harrisMultiplierOneChart D C g) = e g.val := by
  exact congrArg Subtype.val
    ((σm).unitaryEquivKernel.apply_symm_apply (harrisMultiplierKernelEquiv D C g))

theorem harrisMultiplierOneChart_symm_apply (g : U) :
    ((harrisMultiplierOneChart D C).symm g).val = (e).symm ((σm).unitaryInclusion g) :=
  rfl

omit [IsScalarTower E F A] in
/-- For a positive multiplier the absolute multiplier-one condition is equivalent to
multiplier one. -/
theorem normOne_eq_multiplierKernel (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) :
    G₁ = G₀ := by
  ext g
  constructor
  · intro hg
    change multiplier σ g = 1
    have hsq : (multiplier σ g) ^ 2 = 1 := hg
    have hreal : (multiplier σ g : ℝ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : ℝˣ => (u : ℝ)) hsq
    have h := hpos ⟨g, hg⟩
    apply Units.ext
    change (multiplier σ g : ℝ) = 1
    nlinarith
  · intro hg
    change (multiplier σ g) ^ 2 = 1
    rw [show multiplier σ g = 1 from hg, one_pow]

/-- The multiplier is positive on the whole group if the distinguished signature has
rank at least three or there is a second real place. -/
theorem harrisMultiplier_pos (hn : 0 < n) (hr : 3 ≤ n ∨ ∃ i : I, i ≠ d)
    (g : G) : 0 < (multiplier σ g : ℝ) :=
  D.realMultiplier_positive C hr g

/-- In the positive-multiplier case the slice of absolute multiplier one is the
matrix unitary group. -/
def harrisNormOneChart (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) : G₁ ≃ₜ* U where
  toMulEquiv := (MulEquiv.subgroupCongr (normOne_eq_multiplierKernel D hpos)).trans
    (harrisMultiplierOneChart D C).toMulEquiv
  continuous_toFun := by
    exact (harrisMultiplierOneChart D C).continuous.comp
      (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    exact (continuous_subtype_val.subtype_mk _).comp
      (harrisMultiplierOneChart D C).symm.continuous

theorem harrisNormOneChart_apply (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) (g : G₁) :
    (σm).unitaryInclusion (harrisNormOneChart D C hpos g) = e g.val :=
  harrisMultiplierOneChart_apply D C
    (MulEquiv.subgroupCongr (normOne_eq_multiplierKernel D hpos) g)

theorem harrisNormOneChart_symm_apply (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) (g : U) :
    ((harrisNormOneChart D C hpos).symm g).val = (e).symm ((σm).unitaryInclusion g) :=
  rfl

end Langlands.Shimura.KottwitzReal
