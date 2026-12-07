import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtensionStatement
import Langlands.Representation.Archimedean.RealPrincipalSeriesQuotientProof
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientProof
import Langlands.Representation.Archimedean.ComplexStandardSurjectionInjectiveReduction

/-!
# Irreducible admissible blocks as quotients of principal series

An irreducible admissible block of `GL_n(ℝ)` or `GL_n(ℂ)` is a `(𝔤, K)`-quotient of the
`K`-finite principal series of a list of `n` characters. Hence the distributional-quotient
property `PrincipalSeriesDistributionQuotientFor` holds for `ℝ`, and for `ℂ` it follows from
`ComplexPrincipalSeriesBanachExtensionStatement`. See the paired Markdown.
-/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealStrictCharacterLanglandsQuotient
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient

open RealPrincipalSeriesBanachExtension

section General

variable {F : Type} [RCLike F] {n : ℕ}

/-- The `K`-finite functions of the block `π` are a `(𝔤, K)`-quotient of the `K`-finite
functions of `principalSeries F n χ`: some surjective complex-linear map between them carries
the action of `K` and the right derivatives along real matrices on the principal series to
`π.gkRep` and `π.gkLie`. -/
def IsPrincipalSeriesQuotient (π : Block F n) (χ : ℕ → Fˣ → ℂ) : Prop :=
  ∃ B : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ] π.KFinite,
    (∀ k w, B (principalSeriesRep F n χ k w) = π.gkRep k (B w)) ∧
    (∀ (X : Matrix (Fin n) (Fin n) F) w,
      B (principalSeriesLie F n χ (1 ⊗ₜ X) w) = π.gkLie (1 ⊗ₜ X) (B w)) ∧
    Function.Surjective B

/-- A block that is a `(𝔤, K)`-quotient of a principal series with the Banach extension
property satisfies the conclusion of `PrincipalSeriesDistributionQuotientFor`. -/
theorem distributionQuotient_of_isPrincipalSeriesQuotient (π : Block F n)
    (hπ : π.IsIrreducibleAdmissible) {χ : ℕ → Fˣ → ℂ}
    (hχ : ∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b)
    (hext : PrincipalSeriesBanachExtension.{0} F n χ) (hq : IsPrincipalSeriesQuotient π χ) :
    letI : MeasurableSpace (unitaryCompact F n) := borel _
    ∃ χ : ℕ → Fˣ → ℂ,
      (∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b) ∧
      ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
        (ν : Fin r → MeasureTheory.Measure (unitaryCompact F n)),
        (∀ j, MeasureTheory.IsFiniteMeasure (ν j)) ∧
        (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
        (∀ f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
          distributionTransform F D c ν f ∈ π.KFinite) ∧
        ∀ f ∈ π.KFinite,
          ∃ f' ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
            distributionTransform F D c ν f' = f := by
  obtain ⟨B, hBK, hBX, hB⟩ := hq
  exact distributionQuotient_of_surjective π hπ hχ hext B hBK hBX hB

/-- A continuous homomorphism into `ℂˣ`, read as a complex-valued function, is continuous,
takes `1` to `1` and is multiplicative. -/
theorem isCharacter_units {A : Type*} [Monoid A] [TopologicalSpace A] (φ : A →ₜ* ℂˣ) :
    Continuous (fun x => (φ x : ℂ)) ∧ (φ 1 : ℂ) = 1 ∧
      ∀ a b, (φ (a * b) : ℂ) = (φ a : ℂ) * (φ b : ℂ) :=
  ⟨Units.continuous_val.comp (map_continuous φ), by simp, fun a b => by simp⟩

end General

/-! ### `GL_n(ℝ)` -/

section Real

variable {n : ℕ}

theorem realPositionCharacter_map_character_isCharacter (cs : List RealCharacterData) (i : ℕ) :
    Continuous (realPositionCharacter (cs.map RealBlock.character) i) ∧
      realPositionCharacter (cs.map RealBlock.character) i 1 = 1 ∧
      ∀ a b, realPositionCharacter (cs.map RealBlock.character) i (a * b) =
        realPositionCharacter (cs.map RealBlock.character) i a *
          realPositionCharacter (cs.map RealBlock.character) i b := by
  induction cs generalizing i with
  | nil => exact ⟨continuous_const, rfl, fun _ _ => (mul_one 1).symm⟩
  | cons c cs ih =>
    cases i with
    | zero => exact isCharacter_units c.character
    | succ p => exact ih p

/-- Every irreducible admissible block of `GL_n(ℝ)` is a `(𝔤, K)`-quotient of the principal
series of some list of `n` real characters. -/
theorem exists_isPrincipalSeriesQuotient_real (π : Block ℝ n)
    (hπ : π.IsIrreducibleAdmissible) :
    ∃ cs : List RealCharacterData, cs.length = n ∧
      IsPrincipalSeriesQuotient π (realPositionCharacter (cs.map RealBlock.character)) := by
  obtain ⟨cs, hcs, B, hB0, hB⟩ := realPrincipalSeriesQuotient.{0} n π.KFinite π.gkRep π.gkLie
    (isRealGKModule_kFinite π.space π.smooth (fun k _ f hf => π.translate k f hf) π.derivative)
    hπ.1 hπ.2
  let ds := cs.map RealBlock.character
  let eK := kFiniteStandardEquiv (n := n) cs
  have hsurj : Function.Surjective B := hB.surjective hπ.1 hB0
  refine ⟨cs, hcs, B ∘ₗ eK.symm.toLinearMap, fun k w => ?_, fun X w => ?_,
    hsurj.comp eK.symm.surjective⟩
  · have h1 : eK.symm (principalSeriesRep ℝ n (realPositionCharacter ds) k w) =
        realStandardRep n ds k (eK.symm w) := by
      rw [LinearEquiv.symm_apply_eq, kFiniteStandardEquiv_realStandardRep,
        LinearEquiv.apply_symm_apply]
    change B (eK.symm _) = π.gkRep k (B (eK.symm w))
    rw [h1, hB.map_realStandardRep]
  · have h1 : eK.symm (principalSeriesLie ℝ n (realPositionCharacter ds) (1 ⊗ₜ X) w) =
        realStandardLie n ds (1 ⊗ₜ X) (eK.symm w) := by
      rw [LinearEquiv.symm_apply_eq, kFiniteStandardEquiv_realStandardLie,
        LinearEquiv.apply_symm_apply]
    change B (eK.symm _) = π.gkLie (1 ⊗ₜ X) (B (eK.symm w))
    rw [h1, hB.map_realStandardLie]

/-- The distributional-quotient property of irreducible admissible blocks of `GL_n(ℝ)`. -/
theorem principalSeriesDistributionQuotientFor_real : PrincipalSeriesDistributionQuotientFor ℝ := by
  intro n π hπ
  obtain ⟨cs, hcs, hq⟩ := exists_isPrincipalSeriesQuotient_real π hπ
  have hext : PrincipalSeriesBanachExtension.{0} ℝ n
      (realPositionCharacter (cs.map RealBlock.character)) := by
    obtain _ | r := n
    · exact principalSeriesBanachExtension_zero _
    · exact principalSeriesBanachExtension_succ cs hcs
  exact distributionQuotient_of_isPrincipalSeriesQuotient π hπ
    (realPositionCharacter_map_character_isCharacter cs) hext hq

end Real

/-! ### `GL_n(ℂ)` -/

section Complex

variable {n : ℕ}

theorem complexPositionCharacter_isCharacter (ds : List ComplexCharacterData) (i : ℕ) :
    Continuous (complexPositionCharacter ds i) ∧ complexPositionCharacter ds i 1 = 1 ∧
      ∀ a b, complexPositionCharacter ds i (a * b) =
        complexPositionCharacter ds i a * complexPositionCharacter ds i b := by
  induction ds generalizing i with
  | nil => exact ⟨continuous_const, rfl, fun _ _ => (mul_one 1).symm⟩
  | cons d ds ih =>
    cases i with
    | zero => exact isCharacter_units d.character
    | succ p => exact ih p

/-- Every irreducible admissible block of `GL_n(ℂ)` is a `(𝔤, K)`-quotient of the principal
series of some list of `n` complex characters. -/
theorem exists_isPrincipalSeriesQuotient_complex (π : Block ℂ n)
    (hπ : π.IsIrreducibleAdmissible) :
    ∃ ds : List ComplexCharacterData, ds.length = n ∧
      IsPrincipalSeriesQuotient π (complexPositionCharacter ds) := by
  obtain ⟨ds, hds, -, A, hA0, hA⟩ := complexLanglandsQuotient.{0} n π.KFinite π.gkRep π.gkLie
    (isComplexGKModule_kFinite π.space π.smooth (fun k _ f hf => π.translate k f hf)
      π.derivative)
    hπ.1 hπ.2
  have hsurj : Function.Surjective A := by
    rcases hπ.1.2 (LinearMap.range A)
      (fun k _ ⟨w, hw⟩ => ⟨complexStandardRep n ds k w, by rw [hA.map_rep, hw]⟩)
      (fun Y _ ⟨w, hw⟩ => ⟨complexStandardLie n ds Y w, by rw [hA.map_lie, hw]⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) hA0
    · exact LinearMap.range_eq_top.1 h
  exact ⟨ds, hds, A, fun k w => hA.map_rep k w, fun X w => hA.map_lie (1 ⊗ₜ X) w, hsurj⟩

/-- The distributional-quotient property of irreducible admissible blocks of `GL_n(ℂ)`,
from the Banach extension property of complex minimal principal series. -/
theorem principalSeriesDistributionQuotientFor_complex_of_banachExtension
    (h : ComplexPrincipalSeriesBanachExtensionStatement.{0}) :
    PrincipalSeriesDistributionQuotientFor ℂ := by
  intro n π hπ
  obtain ⟨ds, hds, hq⟩ := exists_isPrincipalSeriesQuotient_complex π hπ
  exact distributionQuotient_of_isPrincipalSeriesQuotient π hπ
    (complexPositionCharacter_isCharacter ds) (h n ds hds) hq

end Complex

end Langlands.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient
