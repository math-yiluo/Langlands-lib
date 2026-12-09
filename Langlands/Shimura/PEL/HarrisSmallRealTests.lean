import Langlands.Shimura.PEL.HarrisSmallSimilitudes
import Langlands.Shimura.PEL.HarrisKottwitzRealInputs

/-! # Real test functions on a small presentation of the unitary datum -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal MeasureTheory _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₀ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ

/-- The comparison on the full real centres is induced by the point isomorphism. -/
def centerEquiv : Subgroup.center G₀ ≃* Subgroup.center G :=
  Subgroup.centerCongr (S.pointEquiv ℝ)

@[simp]
theorem centerEquiv_val (z : Subgroup.center G₀) :
    (S.centerEquiv z).val = S.pointEquiv ℝ z.val := rfl

@[simp]
theorem centerEquiv_scalarCentral (r : ℝˣ) : S.centerEquiv (scalarCentral σ₀ r) = scalarCentral σ r :=
  Subtype.ext (S.pointEquiv_scalarPoint r)

/-- Pull a character of the real centre back to the small presentation. -/
def smallCharacter (χ : Subgroup.center G →* ℂˣ) : Subgroup.center G₀ →* ℂˣ :=
  χ.comp S.centerEquiv.toMonoidHom

@[simp]
theorem smallCharacter_apply (χ : Subgroup.center G →* ℂˣ) (z : Subgroup.center G₀) :
    S.smallCharacter χ z = χ (S.centerEquiv z) := rfl

@[simp]
theorem smallCharacter_inv (χ : Subgroup.center G →* ℂˣ) :
    S.smallCharacter (χ⁻¹) = (S.smallCharacter χ)⁻¹ := rfl

/-- Smoothness is transported by composing the linear coordinates of the small algebra
with the inverse isomorphism of the two real algebras. -/
theorem isSmoothReal_comp_pointEquiv {f : G → ℂ} (hf : (σ).IsSmoothReal f) :
    (σ₀).IsSmoothReal (f ∘ S.pointEquiv ℝ) := by
  intro d c g₀
  let c' := (S.rationalTensorEquiv ℝ).symm.toLinearEquiv.trans c
  have hc (g : G₀) : c' (S.pointEquiv ℝ g).realElement = c g.realElement := by
    change c ((S.rationalTensorEquiv ℝ).symm ((S.pointEquiv ℝ g).realElement)) = _
    rw [pointEquiv_realElement, AlgEquiv.symm_apply_apply]
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf d c' (S.pointEquiv ℝ g₀)
  refine ⟨Ω, F, hΩ, hc g₀ ▸ hg₀, hF, fun g hg => ?_⟩
  simpa only [Function.comp_apply, hc] using hfF (S.pointEquiv ℝ g) ((hc g).symm ▸ hg)

/-- Pull a real test function back along the point homeomorphism. -/
def smallTest {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) :
    TestFunction σ₀ (S.smallCharacter χ) where
  toFun := f.toFun ∘ S.pointEquiv ℝ
  smooth := S.isSmoothReal_comp_pointEquiv f.smooth
  compact := f.compact.comp_homeomorph S.normOneHomeomorph.toHomeomorph
  equivariant r g := by
    simpa only [Function.comp_apply, map_mul, pointEquiv_scalarPoint, smallCharacter_apply,
      centerEquiv_scalarCentral] using f.equivariant r (S.pointEquiv ℝ g)

@[simp]
theorem smallTest_toFun {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) (g : G₀) :
    (S.smallTest f).toFun g = f.toFun (S.pointEquiv ℝ g) := rfl

theorem smallTest_isCentrallyCovariant {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ)
    (hf : IsCentrallyCovariant D f) : IsCentrallyCovariant S.datum (S.smallTest f) := by
  intro z g
  simpa only [smallTest_toFun, map_mul, smallCharacter_apply, centerEquiv_val] using
    hf (S.centerEquiv z) (S.pointEquiv ℝ g)

/-- Transport the chosen slice measure along the inverse homeomorphism. -/
def smallMeasure (μ : Measure (normOne σ)) : Measure (normOne σ₀) :=
  Measure.map S.normOneHomeomorph.symm μ

instance smallMeasure_isHaar (μ : Measure (normOne σ)) [μ.IsHaarMeasure] :
    (S.smallMeasure μ).IsHaarMeasure := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Module.Finite ℚ S.algebra := S.datum.finite_rat
  exact S.normOneHomeomorph.symm.isHaarMeasure_map μ

theorem normOneHomeomorph_measurePreserving (μ : Measure (normOne σ)) :
    MeasurePreserving S.normOneHomeomorph (S.smallMeasure μ) μ :=
  ⟨S.normOneHomeomorph.continuous.measurable,
    S.normOneHomeomorph.toHomeomorph.toMeasurableEquiv.symm.map_symm_map⟩

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
