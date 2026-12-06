import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTrace
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisNormOneMaximalCompact
import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs

/-!
# Left compact finiteness on the Harris norm-one group

Restriction transports left compact finiteness from Harris test functions to
continuous functions on the norm-one group.
-/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField Langlands.Archimedean
open Langlands.FiniteVectors Langlands.FunctionAction

universe u v w

section TestFunction

variable {B : Type w} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {ι : AlgebraInvolution ℚ B} {ξ : Subgroup.center (ι.Points ℝ) →* ℂˣ}

/-- The continuous restriction of a Harris test function to `|ν| = 1`. -/
def normOneTestFunction (f : TestFunction ι ξ) : C(↥(normOne ι), ℂ) :=
  { toFun := fun g => f.toFun g.val
    continuous_toFun := (continuous_of_isSmoothReal ι f.smooth).comp continuous_subtype_val }

/-- The norm-one restriction has compact support. -/
theorem hasCompactSupport_normOneTestFunction (f : TestFunction ι ξ) :
    HasCompactSupport (normOneTestFunction f) :=
  f.compact

end TestFunction

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalInvolution.Points ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}

/-- Restriction to `|ν| = 1` preserves finiteness of the span of left compact translates. -/
theorem finiteDimensional_compactLeftTranslateSpan_normOneTestFunction (f : TestFunction σ χ)
    (hf : IsLeftCompactFinite D C f.toFun) :
    letI : Module.Finite ℚ A := D.finite_rat
    FiniteDimensional ℂ (compactLeftTranslateSpan (harrisNormOneCompact D C)
      (normOneTestFunction f)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let Λ := functionRepresentation (D.archimedeanCentralizer C) G
  let O := orbitSpan Λ f.toFun
  let : FiniteDimensional ℂ O := hf
  let restrict : (G → ℂ) →ₗ[ℂ] G₁ → ℂ :=
    { toFun := fun φ g => φ g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S := O.map restrict
  let : FiniteDimensional ℂ S := Module.Finite.map O restrict
  let T := compactLeftTranslateSpan (harrisNormOneCompact D C) (normOneTestFunction f)
  let coeMap : C(G₁, ℂ) →ₗ[ℂ] G₁ → ℂ := ContinuousMap.coeFnLinearMap ℂ
  have hspan : T ≤ S.comap coeMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let k' : D.archimedeanCentralizer C := ⟨k.val.val, k.property⟩
    exact ⟨Λ k' f.toFun, action_mem_orbitSpan Λ k' f.toFun, rfl⟩
  let toRestriction : T →ₗ[ℂ] S := coeMap.restrict (fun _ hx => Submodule.mem_comap.mp (hspan hx))
  have hinj : Function.Injective toRestriction := by
    intro x y hxy
    apply Subtype.ext
    apply ContinuousMap.coe_injective
    exact congrArg (fun z : S => z.val) hxy
  exact FiniteDimensional.of_injective toRestriction hinj

end Langlands.Shimura.KottwitzReal
