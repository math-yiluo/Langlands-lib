import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension
import Langlands.Representation.Archimedean.RealPrincipalSeriesQuotientProof

/-! Distribution realizations that retain the specified principal-series coefficient map. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct ZeroAtInfty

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open PrincipalSeriesBlockRealization HeightWeightedSmoothVectors BlockUniformGrowth

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {n : ℕ}

/-- The given map from the compact-finite principal series is represented pointwise by a finite
sum of compactly supported distributions along skew-Hermitian directions. -/
def HasPrincipalSeriesDistributionRealization (π : Block F n) (χ : ℕ → Fˣ → ℂ)
    (A : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ] π.KFinite) : Prop :=
  letI : MeasurableSpace (unitaryCompact F n) := borel _
  ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
    (ν : Fin r → Measure (unitaryCompact F n)),
    (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
    ∀ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
      distributionTransform F D c ν w = (A w).val

/-- Banach extension realizes a specified intertwiner to an irreducible admissible block,
including its values on every input. -/
theorem hasPrincipalSeriesDistributionRealization_of_intertwines (π : Block F n)
    (hπ : π.IsIrreducibleAdmissible) {χ : ℕ → Fˣ → ℂ}
    (hext : PrincipalSeriesBanachExtension.{0} F n χ)
    (A : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ] π.KFinite)
    (hAK : ∀ k w, A (principalSeriesRep F n χ k w) = π.gkRep k (A w))
    (hAX : ∀ (X : Matrix (Fin n) (Fin n) F) w,
      A (principalSeriesLie F n χ (1 ⊗ₜ X) w) = π.gkLie (1 ⊗ₜ X) (A w)) :
    HasPrincipalSeriesDistributionRealization π χ A := by
  obtain ⟨N, hN⟩ := exists_uniform_hasWordGrowth π hπ
  let R := HeightWeightedRightTranslation.representation (A := Matrix (Fin n) (Fin n) F) (N + 1)
  have hR : IsContinuousRepresentation R := HeightWeightedRightTranslation.heightWeightedRightTranslation _ _
  let ι := (blockRealization π hN).comp A
  have hι : IsSmoothGKIntertwiner F n R (principalSeriesRep F n χ) (principalSeriesLie F n χ) ι :=
    ⟨fun k w => by
      change blockRealization π hN (A _) = _
      rw [hAK, blockRealization_gkRep]
      rfl,
     fun X w => by
      change blockRealization π hN (A _) = _
      rw [hAX, blockRealization_gkLie]
      rfl⟩
  have hfun (w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n))
      (g : Langlands.GeneralLinear n F) :
      weightedEval n N (R g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (ι w))) =
        (A w).val g := by
    rw [DerivativeSmoothVectors.derivativeCLM_apply, iteratedLieDerivative_nil]
    exact weightedEval_translate_weightedVector (hasHeightDerivativeBound_of_mem π hN (A w)) g
  obtain ⟨r, D, c, ν, hν, hD, hrep⟩ := exists_distributionTransform_eq hext R hR ι hι (weightedEval n N)
  exact ⟨r, D, c, ν, hν, hD, fun w => funext fun g => (hrep w g).trans (hfun w g)⟩

open RealPrincipalSeriesBanachExtension

private theorem realCharacterList_character (cs : List RealCharacterData) (p : ℕ) :
    Continuous (realPositionCharacter (cs.map RealBlock.character) p) ∧
      realPositionCharacter (cs.map RealBlock.character) p 1 = 1 ∧
      ∀ a b, realPositionCharacter (cs.map RealBlock.character) p (a * b) =
        realPositionCharacter (cs.map RealBlock.character) p a *
          realPositionCharacter (cs.map RealBlock.character) p b := by
  induction cs generalizing p with
  | nil => simp [realPositionCharacter, continuous_const]
  | cons c cs ih =>
    cases p with
    | zero =>
      change Continuous (fun x => (c.character x : ℂ)) ∧ _
      exact ⟨Units.continuous_val.comp c.character.continuous, by simp [realPositionCharacter],
        by intro a b; simp [realPositionCharacter]⟩
    | succ p => exact ih p

/-- The real principal series of a character list of length equal to the rank has Banach extension. -/
theorem realCharacterList_banachExtension (cs : List RealCharacterData) (hcs : cs.length = n) :
    PrincipalSeriesBanachExtension.{0} ℝ n (realPositionCharacter (cs.map RealBlock.character)) := by
  cases n with
  | zero => exact principalSeriesBanachExtension_zero _
  | succ n => exact principalSeriesBanachExtension_succ cs hcs

/-- A real irreducible admissible block has a surjective principal-series intertwiner with a
specified character list and its character data. -/
theorem exists_realPrincipalSeriesSurjection (π : Block ℝ n) (hπ : π.IsIrreducibleAdmissible) :
    ∃ cs : List RealCharacterData, cs.length = n ∧
      let χ := realPositionCharacter (cs.map RealBlock.character)
      (∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b) ∧
      ∃ A : kFiniteFunctions (principalSeries ℝ n χ) (unitaryCompact ℝ n) →ₗ[ℂ] π.KFinite,
        Function.Surjective A ∧
        (∀ k w, A (principalSeriesRep ℝ n χ k w) = π.gkRep k (A w)) ∧
        ∀ (X : Matrix (Fin n) (Fin n) ℝ) w,
          A (principalSeriesLie ℝ n χ (1 ⊗ₜ X) w) = π.gkLie (1 ⊗ₜ X) (A w) := by
  have hgk : IsRealGKModule n π.gkRep π.gkLie :=
    isRealGKModule_kFinite π.space π.smooth (fun k _ => π.translate k) π.derivative
  obtain ⟨cs, hcs, T, hT₀, hT⟩ := realPrincipalSeriesQuotient n π.KFinite π.gkRep π.gkLie hgk hπ.1 hπ.2
  let e := kFiniteStandardEquiv (n := n) cs
  refine ⟨cs, hcs, realCharacterList_character cs, T.comp e.symm.toLinearMap,
    (hT.surjective hπ.1 hT₀).comp e.symm.surjective, ?_, ?_⟩
  · intro k w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← kFiniteStandardEquiv_realStandardRep cs k v]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.symm_apply_apply]
      using hT.map_realStandardRep k v
  · intro X w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← kFiniteStandardEquiv_realStandardLie cs X v]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.symm_apply_apply]
      using hT.map_realStandardLie (1 ⊗ₜ X) v

/-- The principal-series distribution quotient property over the real field. -/
theorem realPrincipalSeriesDistributionQuotient : PrincipalSeriesDistributionQuotientFor ℝ := by
  intro n π hπ
  obtain ⟨cs, hcs, hχ, A, hA, hAK, hAX⟩ := exists_realPrincipalSeriesSurjection π hπ
  let χ := realPositionCharacter (cs.map RealBlock.character)
  obtain ⟨r, D, c, ν, hν, hD, hrep⟩ := hasPrincipalSeriesDistributionRealization_of_intertwines π hπ
    (realCharacterList_banachExtension cs hcs) A hAK hAX
  refine ⟨χ, hχ, r, D, c, ν, hν, hD, ?_, ?_⟩
  · intro f hf
    rw [hrep ⟨f, hf⟩]
    exact (A ⟨f, hf⟩).2
  · intro f hf
    obtain ⟨w, hw⟩ := hA ⟨f, hf⟩
    exact ⟨w.val, w.2, (hrep w).trans (congrArg Subtype.val hw)⟩

end Langlands.NormalizedIntertwining.Archimedean
