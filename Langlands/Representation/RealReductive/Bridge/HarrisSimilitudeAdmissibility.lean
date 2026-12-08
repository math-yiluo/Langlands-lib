import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeCompact

/-!
# Admissibility for the Harris stabilizer

Admissibility for the Cartan fixed subgroup implies admissibility for its
Harris compact subgroup and for the full Harris stabilizer.
-/

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
open Langlands.Shimura.KottwitzReal
open scoped Matrix

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "K" => RealReductiveGroup.maximalCompact (harrisSimilitude D C)
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₁" => normOneCompactStabilizer D C
local notation "L" => harrisSimilitudeNormOneCompact D C

/-- The Cartan fixed subgroup in the norm-one group has the same topology
and group structure as its image in the full group. -/
def harrisSimilitudeNormOneCompactEquiv :
    letI : Module.Finite ℚ A := D.finite_rat
    L ≃ₜ* K := by
  let : Module.Finite ℚ A := D.finite_rat
  exact {
    toMulEquiv := Subgroup.subgroupOfEquivOfLe (harrisSimilitude_maximalCompact_le_normOne D C)
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- Admissibility transfers from the Cartan fixed subgroup to the Harris stabilizer. -/
theorem isAdmissible_harrisStabilizer
    {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : AlgebraInvolution.Points σ ℝ →* (V →L[ℂ] V))
    (hπ : letI : Module.Finite ℚ A := D.finite_rat
      Archimedean.IsAdmissible π K) : Archimedean.IsAdmissible π K∞ := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := harrisSimilitudeNormOneCompactEquiv D C
  let π₁ := π.comp (G₁).subtype
  have hL : Archimedean.IsAdmissible π₁ L := by
    intro d τ hτ
    let τK := τ.comp e.symm.toMonoidHom
    have : FiniteDimensional ℂ (intertwiners π K d τK) :=
      hπ d τK (hτ.comp e.symm.continuous)
    apply Submodule.finiteDimensional_of_le (S₂ := intertwiners π K d τK)
    intro T hT k x
    exact hT (e.symm k) x
  have h₁ : Archimedean.IsAdmissible π₁ K₁ :=
    (isAdmissible_iff_of_normOneCompactStabilizer_le D C π₁ L
      (isCompact_harrisSimilitude_cartanOnNormOne D C)
      (normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne D C)).mp hL
  intro d τ hτ
  let j := normOneCompactInclusion D C
  let τ₁ := τ.comp j
  have : FiniteDimensional ℂ (intertwiners π₁ K₁ d τ₁) :=
    h₁ d τ₁ (hτ.comp (continuous_normOneCompactInclusion D C))
  apply Submodule.finiteDimensional_of_le (S₂ := intertwiners π₁ K₁ d τ₁)
  intro T hT k x
  exact hT (j k) x

end Langlands.RealReductive.Bridge
