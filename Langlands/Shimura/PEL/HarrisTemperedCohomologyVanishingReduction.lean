import Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs

/-! # Tempered cohomology vanishing from its three inputs

The three propositions of `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs`
(the infinitesimal character of the `K_∞`-finite vectors, Wigner's lemma for the
whole centre of `U(𝔤)`, and the Borel–Wallach classification of tempered
representations with cohomology) imply `HarrisTemperedCohomologyVanishingStatement`.
The file proves this implication. -/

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

/-- The three inputs imply the vanishing of the relative Lie algebra cohomology of the
tempered representations outside the discrete-series packet. -/
def HarrisTemperedCohomologyVanishingReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisFinitePartInfinitesimalCharacterStatement.{u,v,w,h} D C →
  HarrisCohomologyInfinitesimalCharacterStatement.{u,v,w,a,h} D C ρ →
  HarrisTemperedCohomologicalDiscreteSeriesStatement.{u,v,w,a,h} D C ρ →
  HarrisTemperedCohomologyVanishingStatement.{u,v,w,a,h} D C ρ

/-- Proof of `HarrisTemperedCohomologyVanishingReductionStatement`: a nonzero
cohomology group would make the representation a member of the packet. -/
theorem harrisTemperedCohomologyVanishingReduction [FiniteDimensional L W] :
    HarrisTemperedCohomologyVanishingReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hzc hinf hds hρ χ hχ μ hμ P hP htemp hnot i
  by_contra hsub
  rw [not_subsingleton_iff_nontrivial] at hsub
  have hP' := hzc χ⁻¹ P hP
  have hdual := hinf hρ χ hχ P hP hP' i hsub
  exact hnot ⟨hds hρ χ hχ μ hμ P hP htemp hdual i hsub, hP, hdual⟩

end Langlands.Shimura.KottwitzReal
