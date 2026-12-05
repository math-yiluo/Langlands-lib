import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction
import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactor
import Langlands.Shimura.PEL.HarrisKottwitzComponentCount
import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient

/-! # Reduction of the Harris archimedean factor to discrete-series parametrization -/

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

private def packetSetoid (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) :
    Setoid {P : RealRepresentation.{u,v,w,h} D C // IsPacketMember D C ρ μ χ P} := by
  let rel : Setoid (RealRepresentation.{u,v,w,h} D C) :=
    ⟨RealRepresentation.IsEquivalent, RealRepresentation.isEquivalent_equivalence D C⟩
  exact Setoid.comap Subtype.val rel

/-- Equivalence classes of the actual Hilbert realizations satisfying the packet predicate. -/
abbrev HarrisPacketClasses (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) :=
  Quotient (packetSetoid.{u,v,w,a,h} D C ρ μ χ)

private def packetEnumerationEquiv (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    {m : ℕ} (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
    (hsep : Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j))
    (hmem : ∀ i, IsPacketMember D C ρ μ χ (packet i))
    (hcover : ∀ P : RealRepresentation.{u,v,w,h} D C,
      IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) :
    Fin m ≃ HarrisPacketClasses.{u,v,w,a,h} D C ρ μ χ := by
  refine Equiv.ofBijective (fun i => Quotient.mk _ ⟨packet i, hmem i⟩) ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact hsep hne (Quotient.exact hij)
  · intro q
    refine Quotient.inductionOn q ?_
    intro P
    obtain ⟨i, hi⟩ := hcover P.val P.property
    exact ⟨i, Quotient.sound hi.symm⟩

/-- The Harish-Chandra parametrization input for the Harris packet at the dual
infinitesimal character and inverse central character. The packet classes admit
a bijection with the Weyl cosets in permutation coordinates. -/
def HarrisDiscreteSeriesWeylParametrizationStatement : Prop :=
  let : Module.Finite ℚ A := D.finite_rat
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  IsIrreducibleCoefficient D ρ →
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    Nonempty
      (HarrisPacketClasses.{u,v,w,a,h} D C ρ μ χ ≃
        HarrisWeylQuotient C.distinguished (lt_trans Nat.zero_lt_one C.rank_gt_one))

/-- The Weyl parametrization suffices for Kottwitz's archimedean factor identity. -/
def HarrisArchimedeanFactorReductionStatement : Prop :=
  HarrisDiscreteSeriesWeylParametrizationStatement.{u,v,w,a,h} D C ρ →
    HarrisArchimedeanFactorStatement.{u,v,w,a,h} D C ρ

theorem harrisArchimedeanFactorReduction :
    HarrisArchimedeanFactorReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hClass hPos hIrr μ hHaar χ m packet hχ hSep hMem hCover
  obtain ⟨params⟩ := hClass hPos hIrr μ hHaar χ hχ
  have hCard := Nat.card_congr
    ((packetEnumerationEquiv D C ρ μ χ packet hSep hMem hCover).trans params)
  rw [Nat.card_fin] at hCard
  rw [harrisKottwitzComponentCount D C hPos, mul_one]
  exact hCard.trans (harrisWeylQuotientCard C.distinguished _)

end Langlands.Shimura.KottwitzReal
