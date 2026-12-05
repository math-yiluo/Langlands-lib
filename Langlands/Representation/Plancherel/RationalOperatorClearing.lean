import Langlands.Representation.Plancherel.RationalUnramifiedOperatorContinuation

/-! # Clearing presentations of continued operator families -/

noncomputable section

open scoped NNReal

namespace Langlands.Plancherel

universe uG uI uV uW

namespace UnramifiedOperatorFamily

variable {L : Type uG} [Group L] [TopologicalSpace L]
  {I : Type uI} {ν : I → (L →* ℝ≥0ˣ)}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {Ω : Set (unramifiedCharacters ν)} {A : Ω → V →ₗ[ℂ] W}

/-- A clearing presentation of a continuation `p`: a regular function `c` and an operator
family `N` with `c · num(p) = den(p) · N` at every parameter. -/
def IsClearing (p : RationalOperatorContinuationData Ω A) (c : unramifiedRegularFunctions ν)
    (N : unramifiedCharacters ν → V →ₗ[ℂ] W) : Prop :=
  ∀ χ, c.val χ • p.numerator χ = p.denominator.val χ • N χ

theorem isClearing_iff (p : RationalOperatorContinuationData Ω A)
    (c : unramifiedRegularFunctions ν) (N : unramifiedCharacters ν → V →ₗ[ℂ] W) :
    IsClearing p c N ↔ ∀ χ, c.val χ • p.numerator χ = p.denominator.val χ • N χ :=
  Iff.rfl

end UnramifiedOperatorFamily

end Langlands.Plancherel
