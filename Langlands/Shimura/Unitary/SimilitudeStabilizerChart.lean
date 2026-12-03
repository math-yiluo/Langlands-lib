import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Unitary.SimilitudeArchimedean

/-! # The real chart on the Harris archimedean stabilizer -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "G" => D.rationalInvolution.Points ℝ
local notation "H" => HarrisRealGroup n I d
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "h₀" => (harrisArchimedeanHom n I d).hom

private theorem mem_harrisKInfinity_iff_matrix {m : ℕ} {J : Type*} [DecidableEq J] {c : J}
    (g : HarrisRealGroup m J c) :
    g ∈ harrisKInfinity m J c ↔
      ∀ z : ℂ, g.1.1.val * (harrisArchimedeanHom m J c).hom z =
        (harrisArchimedeanHom m J c).hom z * g.1.1.val := by
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg z
    by_cases hz : z = 0
    · rw [hz, map_zero, mul_zero, zero_mul]
    · have h := hg _ ⟨Units.mk0 z hz, rfl⟩
      exact (congrArg (fun k : HarrisRealGroup m J c => k.1.1.val) h).symm
  · rintro hg _ ⟨z, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact (hg (z : ℂ)).symm
    · exact mul_comm _ _

/-- The matrix chart sends the Kottwitz homomorphism to the conjugate of the
Harris homomorphism. -/
theorem realMatrixEquiv_kottwitzRealHom (z : ℂ) :
    D.realMatrixEquiv C (D.kottwitzRealHom C z) = h₀ (star z) := by
  change D.realMatrixEquiv C ((D.realComplexHom C).conj.hom z) = _
  rw [AlgebraInvolution.ComplexHom.conj_hom_apply]
  exact (D.realMatrixEquiv C).apply_symm_apply _

/-- The chart maps the stabilizer of Kottwitz's real homomorphism to the stabilizer
of the Harris matrix-model homomorphism. -/
theorem realSimilitudesEquiv_mem_harrisKInfinity (g : G) :
    chart g ∈ harrisKInfinity n I d ↔ g ∈ D.archimedeanCentralizer C := by
  rw [mem_harrisKInfinity_iff_matrix, D.mem_archimedeanCentralizer_iff C]
  let e := D.realMatrixEquiv C
  let x : ℝ ⊗[ℚ] A := g.1.1.val
  constructor
  · intro h z
    apply e.injective
    change e (x * D.kottwitzRealHom C z) = e (D.kottwitzRealHom C z * x)
    rw [map_mul e, map_mul e]
    change (chart g).1.1.val * D.realMatrixEquiv C (D.kottwitzRealHom C z) =
      D.realMatrixEquiv C (D.kottwitzRealHom C z) * (chart g).1.1.val
    rw [realMatrixEquiv_kottwitzRealHom D C z]
    exact h (star z)
  · intro h z
    have he : x * D.kottwitzRealHom C (star z) = D.kottwitzRealHom C (star z) * x := h (star z)
    have h' := congrArg e he
    rw [map_mul e, map_mul e] at h'
    change (chart g).1.1.val * D.realMatrixEquiv C (D.kottwitzRealHom C (star z)) =
      D.realMatrixEquiv C (D.kottwitzRealHom C (star z)) * (chart g).1.1.val at h'
    rwa [realMatrixEquiv_kottwitzRealHom D C, star_star] at h'

/-- The actual archimedean stabilizer is identified with `harrisKInfinity` by the
real group chart. -/
def archimedeanCentralizerChartEquiv : D.archimedeanCentralizer C ≃* harrisKInfinity n I d where
  toFun g := ⟨chart g.1, (D.realSimilitudesEquiv_mem_harrisKInfinity C g.1).mpr g.2⟩
  invFun k := ⟨(chart).symm k.1, (D.realSimilitudesEquiv_mem_harrisKInfinity C _).mp
    (by simpa only [MulEquiv.apply_symm_apply] using k.2)⟩
  left_inv g := Subtype.ext ((chart).symm_apply_apply g.1)
  right_inv k := Subtype.ext ((chart).apply_symm_apply k.1)
  map_mul' g h := Subtype.ext ((chart).map_mul g.1 h.1)

@[simp] theorem archimedeanCentralizerChartEquiv_coe (g : D.archimedeanCentralizer C) :
    (D.archimedeanCentralizerChartEquiv C g : H) = chart g.1 := rfl

end Langlands.Shimura.CentralSimpleUnitaryData
