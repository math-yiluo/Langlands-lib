import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! # Integrability on a closed Harris orbital quotient -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (f : TestFunction D.rationalInvolution χ)

theorem orbitalTest_eq_scale_smul (γ : G) :
    orbitalTest D γ f.toFun =
      (χ (scalarCentral σ (scale σ γ)) : ℂ) • (fun g : G₁ => f.toFun g.val) := by
  funext g
  exact f.equivariant ⟨scale σ γ, scale_mem_positiveRealScalars σ γ⟩ g.val

/-- Every Harris test function is integrable on a closed ordinary orbit
for a compatible quotient measure. -/
theorem integrable_orbitalTest_of_isClosed_orbit [Module.Finite ℚ A]
    {μ : Measure G₁} {c : ℝ} (γ : G) (M : OrbitalMeasures D C μ γ c)
    (hclosed : IsClosed (Set.range fun x : G₁ => x⁻¹ * normalized σ γ * x)) :
    Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (orbitalTest D γ f.toFun)) M.quotient := by
  letI : T2Space G₁ := t2Space_normOne σ
  letI : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  letI : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  letI := M.haar
  letI := M.rightInvariant
  letI : M.quotient.Regular := M.compatible.regular
  let j := twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) id
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G₁) continuous_id _
      (by simpa only [twistedConj_apply, MonoidHom.id_apply] using hclosed)
  have hf : Continuous (orbitalTest D γ f.toFun) :=
    (continuous_of_isSmoothReal σ f.smooth).comp (continuous_const.mul continuous_subtype_val)
  have hfc : HasCompactSupport (orbitalTest D γ f.toFun) := by
    rw [orbitalTest_eq_scale_smul D f γ]
    exact f.compact.mono (Function.support_const_smul_subset _ _)
  have he : twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) (orbitalTest D γ f.toFun) =
      orbitalTest D γ f.toFun ∘ j := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => rfl
  rw [he]
  exact (hf.comp hj.continuous).integrable_of_hasCompactSupport
    (hfc.comp_isClosedEmbedding hj)

end Langlands.Shimura.KottwitzReal
