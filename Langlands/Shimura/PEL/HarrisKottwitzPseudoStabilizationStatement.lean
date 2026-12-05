import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicity
import Langlands.Shimura.Unitary.DivisionCondition

/-! # Kottwitz's pseudo-stabilization isolates a finite part

Kottwitz (1992), proof of Lemma 4.2 (printed p. 661): for the Harris similitude group of a
division algebra, two archimedean test functions with the same stable orbital integrals and with
traces supported at the dual infinitesimal character have the same automorphic trace
`∑_{π_∞} m(π_f ⊗ π_∞) tr π_∞(f_∞)` at every irreducible admissible finite part `π_f`:

* `HarrisKottwitzPseudoStabilizationStatement`.

See `HarrisKottwitzPseudoStabilizationStatement.md`.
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

/-- **Kottwitz (1992), proof of Lemma 4.2.** Assume the Harris rank alternative. Let `A` be a
division algebra, `ρ` an irreducible coefficient with central character `χ` on the real centre,
`μ` a Haar measure on the norm-one slice and `π` an irreducible admissible complex
representation of `GG(𝔸_f)`. Let `f₁`, `f₂` be test functions (smooth, compactly supported
modulo the positive scalars, transforming by `χ` under them) which both have Kottwitz's stable
orbital values for all semisimple stable classes and whose traces vanish on every real
representation with central character `χ⁻¹` outside the dual infinitesimal character. Let `P j`
be a finite family of real representations unitary on the norm-one slice and with central
character `χ⁻¹`, pairwise infinitesimally inequivalent, containing up to infinitesimal
equivalence every representation with central character `χ⁻¹`, the dual infinitesimal
character and nonzero automorphic multiplicity `m(π ⊗ P)`. Then for all traces `t₁ j`, `t₂ j`
of `f₁`, `f₂` on `P j`, `∑_j m(π ⊗ P j) t₁ j = ∑_j m(π ⊗ P j) t₂ j`.

Origin: Kottwitz applies the trace formula (4.1) on the compact quotient to `h f_∞` and
`h f̄_∞`, where `h` is a Hecke function isolating `π_f` among the finitely many finite parts with
nonzero fixed vectors at a level of `π_f` attached to archimedean components in `Π_∞`; the
geometric sides agree by Lemma 4.1 because the two functions have the same stable orbital
integrals, and the spectral sides reduce to the two sums. -/
def HarrisKottwitzPseudoStabilizationStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  D.IsDivision → (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) → IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  (∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) →
  ∀ {U : Type} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U),
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ f₁ f₂ : TestFunction σ χ,
    HasStableOrbitalValues D C ρ μ f₁.toFun → HasStableOrbitalValues D C ρ μ f₂.toFun →
    (∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      ¬ HasDualInfinitesimalCharacter D C ρ P →
        P.HasTrace μ f₁.toFun 0 ∧ P.HasTrace μ f₂.toFun 0) →
  ∀ (r : ℕ) (P : Fin r → RealRepresentation.{u,v,w,h} D C),
    (Pairwise fun j k => ¬ (P j).IsInfinitesimallyEquivalent (P k)) →
    (∀ j, (P j).IsUnitaryOnNormOne ∧ HasCentralCharacter σ (P j).linearAction χ⁻¹) →
    (∀ Q : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ Q.linearAction χ⁻¹ →
      HasDualInfinitesimalCharacter D C ρ Q → automorphicMultiplicity D C Q π ≠ 0 →
      ∃ j, Q.IsInfinitesimallyEquivalent (P j)) →
  ∀ t₁ t₂ : Fin r → ℂ, (∀ j, (P j).HasTrace μ f₁.toFun (t₁ j)) →
    (∀ j, (P j).HasTrace μ f₂.toFun (t₂ j)) →
    ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t₁ j =
      ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t₂ j

end Langlands.Shimura.KottwitzReal
