import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Kottwitz's archimedean factor `N_∞ = n` for the Harris signatures

Kottwitz (*On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §3, printed p. 659) writes `N_∞ = |Π_∞| · |π₀(G(ℝ)/Z(ℝ))|`, where `Π_∞` is
the discrete-series packet of `G(ℝ)` with the central and infinitesimal characters of the
contragredient of the coefficient system. This module states that `N_∞ = n` for the Harris
signatures, `(n - 1, 1)` at the distinguished real place and definite at the others, when
`3 ≤ n` or there is a second real place. See `HarrisKottwitzArchimedeanFactor.md`.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- **Kottwitz's archimedean factor for the Harris signatures** (Kottwitz 1992, §3, printed
p. 659). Assume that `3 ≤ n` or that there is a real place other than the distinguished one,
and that the complex coefficient system `ξ = ℂ ⊗_L W` is irreducible with central character
`χ`. Let `Π_∞ = {π_1, …, π_m}` be a complete list of pairwise inequivalent members of the
discrete-series packet `IsPacketMember` of `ξ` (essentially discrete series with central
character `χ⁻¹` and the infinitesimal character of the contragredient of `ξ`). Then
`m · |π₀(G(ℝ)/Z(ℝ))| = n`.

For the signatures `(n - 1, 1)` at the distinguished real place and `(n, 0)` at the others,
the packet has `|W_ℂ / W_ℝ| = n` members; under the hypothesis on `n` and the real places
every multiplier on `G(ℝ)` is positive, so `G(ℝ)/Z(ℝ)` is connected. -/
def HarrisArchimedeanFactorStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  IsIrreducibleCoefficient D ρ →
  ∀ (μ : Measure (normOne D.rationalInvolution)), IsHaarMeasure μ →
  ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) (m : ℕ)
    (packet : Fin m → RealRepresentation.{u,v,w,h} D C),
    HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ →
    (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) →
    (∀ i, IsPacketMember D C ρ μ χ (packet i)) →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) →
    m * componentCount D.rationalInvolution = n

end Langlands.Shimura.KottwitzReal
