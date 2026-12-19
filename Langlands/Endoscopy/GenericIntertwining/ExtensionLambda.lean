import Langlands.LocalFactor.CommonClosureSpectralGenerationReduction
import Langlands.LocalFactor.Inductive.SystemStatement

/-! # Induction of the spectral epsilon factor in the generic comparison -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem VirtualRepresentation

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The trivial line on the actual Weil subgroup of an intermediate field. -/
def trivialLine (L : Extension F) : Virtual.{u,v} F L :=
  ExactGrothendieckGroup.characterClass (1 : weilSubgroup F L →ₜ* ℂˣ)

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (E L : Extension F) (h : E.field ≤ L.field) (ψ : AdditiveCharacter F E)
  (μ : SelfDualMeasure F E ψ) (ν : SelfDualMeasure F L (traceCharacter F E L h ψ))

/-- The extension constant with self-dual measures on both fields and the
trace character upstairs, in the positive half-twist convention. -/
def extensionLambda : ℂˣ :=
  conditionalLanglandsConstant F e ε hε E ψ μ (induce F E L h (trivialLine F L)) *
    (conditionalLanglandsConstant F e ε hε L (traceCharacter F E L h ψ) ν
      (trivialLine F L))⁻¹

namespace extensionLambda

/-- The half twists cancel from the quotient by degree-one induction. -/
theorem eq_ratio (hc : Inductive.SystemInductionCorrectionStatement.{u,v} F) :
    extensionLambda F e ε hε E L h ψ μ ν =
      ε E ψ μ.val (induce F E L h (trivialLine F L)) *
        (ε L (traceCharacter F E L h ψ) ν.val (trivialLine F L))⁻¹ := by
  unfold extensionLambda conditionalLanglandsConstant conditionalDeligneValue
  rw [CommonClosureSpectralAnalytic.virtualTwist_induce,
    hc e ε hε E L h ψ μ.val ν.val, degree_virtualTwist]
  have hd : degree F L (trivialLine.{u,v} F L) = 1 :=
    ExactGrothendieckGroup.degree_characterClass _
  rw [hd, zpow_one, mul_inv_cancel_right]
  rfl

/-- Induction at every complex spectral parameter. The exponent is the integer
virtual degree upstairs, before induction. -/
theorem induce_value (hc : Inductive.SystemInductionCorrectionStatement.{u,v} F)
    (x : Virtual.{u,v} F L) (s : ℂ) :
    conditionalLanglandsValue F e ε hε E ψ μ (induce F E L h x) s =
      extensionLambda F e ε hε E L h ψ μ ν ^ degree F L x *
        conditionalLanglandsValue F e ε hε L (traceCharacter F E L h ψ) ν x s := by
  rw [conditionalLanglandsValue_eq, conditionalLanglandsValue_eq,
    eq_ratio F e ε hε E L h ψ μ ν hc]
  unfold conditionalDeligneValue
  rw [CommonClosureSpectralAnalytic.virtualTwist_induce,
    hc e ε hε E L h ψ μ.val ν.val, degree_virtualTwist]
  rfl

/-- The correction `λ₀` for a tensor constituent of dimension `k n₀` in the
unitary case of AGIKMS, Lemma 2.2.2. The dimension is required upstairs. -/
theorem tensor_value (hc : Inductive.SystemInductionCorrectionStatement.{u,v} F)
    (x : Virtual.{u,v} F L) (k n₀ : ℕ) (hd : degree F L x = ↑(k * n₀)) (s : ℂ) :
    conditionalLanglandsValue F e ε hε E ψ μ (induce F E L h x) s =
      extensionLambda F e ε hε E L h ψ μ ν ^ (k * n₀) *
        conditionalLanglandsValue F e ε hε L (traceCharacter F E L h ψ) ν x s := by
  rw [induce_value F e ε hε E L h ψ μ ν hc, hd, zpow_natCast]

end extensionLambda

end Langlands.Endoscopy.GenericIntertwining
