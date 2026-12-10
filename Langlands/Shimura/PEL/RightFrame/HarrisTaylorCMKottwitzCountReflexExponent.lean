import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison
import Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison

/-! # The unramified count exponent -/

open NumberField
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.KottwitzDual

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A F₀ : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Field F₀] [NumberField F₀] [IsCMField F₀] [Algebra.IsQuadraticExtension ℚ F₀]
  {ι : F₀ →+* K} {τ₀ : F₀ →+* ℂ}
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  (C : HarrisSignatureCharts σ n (harrisCMSection E ι τ₀))

/-- In the Harris ranks the count exponent agrees with the power of
residue-field Frobenius at an unramified prime. -/
abbrev CountReflexExponentEqStatement : Prop :=
  (3 ≤ n ∨ ∃ u, u ≠ C.distinguished) →
  IsUnramifiedAt (rationalPrimePlace p) K →
  ∀ (θ : ℂ →+* PadicAlgCl p) (j : ℕ),
    countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j = j

theorem countReflexExponent_eq : CountReflexExponentEqStatement (p := p) C := by
  intro hrank hunr θ j
  have hdeg : localDegree p (countReflexEmbedding θ) C.hodgeFunction =
      inertiaDegree (harrisPlace p (countReflexEmbedding θ) C.distinguishedEmbedding) :=
    localDegree_eq_inertiaDegree_harrisCM C (countReflexEmbedding θ) hrank hunr
  have hpos : 0 < localDegree p (countReflexEmbedding θ) C.hodgeFunction :=
    hodgeOrbitDegree_pos _ _
  unfold countReflexExponent
  rw [← hdeg, Nat.mul_comm, Nat.mul_div_cancel _ hpos]

end Langlands.Shimura.PEL.KottwitzPointCount
