import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # The number of members of the Harris discrete-series packet

Under Harris's rank alternative (`3 ≤ n` or a real place other than the distinguished one), the
discrete-series `L`-packet of the Harris similitude group at the dual infinitesimal character
of an irreducible coefficient has exactly `n` members:

* `HarrisDiscreteSeriesPacketCountStatement`.

See `HarrisDiscreteSeriesPacketCountStatement.md`.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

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

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- **The Harris discrete-series packet has `n` members.** Assume `3 ≤ n` or that there is a
real place other than the distinguished one, and let the coefficient `ρ` be irreducible over
`ℂ` with central character `χ` on the real centre. Then every finite family listing, without
repetition up to `RealRepresentation.IsEquivalent`, all the essentially discrete-series
representations of `GG(ℝ)` with central character `χ⁻¹` and the infinitesimal character of the
contragredient of `ρ` (the packet members `IsPacketMember`, for a Haar measure `μ` on the
norm-one slice) has exactly `n` members.

Origin. Harish-Chandra (1966), Theorems 15 and 16 (printed pp. 94 and 96), count the discrete
series of a connected semisimple group with a compact Cartan subgroup using the Weyl-group
index `|W| / |W_K|` for the regular algebraic parameter. Under the rank alternative the
multiplier of every real point is positive,
so `GG(ℝ)` is the product of the positive scalars and of `∏_τ U(p_τ, q_τ)` with signature
`(n - 1, 1)` at the distinguished place and `(n, 0)` elsewhere, giving
`n! / (n - 1)! = n` classes (Kottwitz 1992, printed pp. 657 and 659: `|Π_∞⁰|`). -/
def HarrisDiscreteSeriesPacketCountStatement [FiniteDimensional L W] : Prop :=
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C),
    (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) →
    (∀ i, IsPacketMember D C ρ μ χ (packet i)) →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) →
    m = n

end Langlands.Shimura.KottwitzReal
