import Langlands.Representation.RankinSelberg.ConjugateZetaIntegrals

/-!
# Complex conjugation of epsilon factors of pairs

For representations `π`, `σ` of general linear groups over a field `F` and the
conjugate representations `π̄ = ConjSpace.rep π`, `σ̄ = ConjSpace.rep σ`, the epsilon
factor of `(π̄, σ̄)` with respect to `ψ⁻¹ = ψ.scale (-1)` is the complex conjugate of
the epsilon factor of `(π, σ)` with respect to `ψ`: if `ε(s, π × σ, ψ) = c q^(-ms)` then
`ε(s, π̄ × σ̄, ψ⁻¹) = c̄ q^(-ms)`.

Conjugating a Whittaker functional gives a Whittaker functional for `ψ⁻¹`, the coefficient
models are conjugate, the zeta integrals satisfy `Z(W̄, W̄', Φ̄)(s) = conj Z(W, W', Φ)(s̄)`, and
the Fourier transform of `Φ̄` for `ψ⁻¹` is the conjugate of the Fourier transform of `Φ`
for `ψ`. Conjugating the whole functional equation then gives the result.
-/

noncomputable section

universe uF uV uW

namespace Langlands.RankinSelberg

open Langlands.GeneralLinear Langlands.Whittaker Langlands.HarmonicAnalysis
open MeasureTheory Polynomial
open scoped ComplexConjugate

/-! ### Conjugate characters and Fourier pairs -/

section Fourier

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

/-- `ψ⁻¹(x) = conj ψ(x)`. -/
theorem UnitaryAdditiveCharacter.scale_neg_one_complex (ψ : UnitaryAdditiveCharacter F)
    (x : F) : (ψ.scale (-1)).complex x = conj (ψ.complex x) := by
  rw [← UnitaryAdditiveCharacter.inv_complex_eq_conj, ← AddChar.map_neg_eq_inv]
  simp

theorem conjSchwartzBruhat_conjSchwartzBruhat {X : Type*} [TopologicalSpace X]
    (Φ : SchwartzBruhat X) : conjSchwartzBruhat (conjSchwartzBruhat Φ) = Φ :=
  Subtype.ext (funext fun x => Complex.conj_conj (Φ x))

variable [MeasurableSpace F] {d : ℕ}

/-- The Fourier transform of `Φ̄` for `ψ⁻¹` is the conjugate of that of `Φ` for `ψ`. -/
theorem rowFourierIntegral_conj (ψ : UnitaryAdditiveCharacter F) (ν : AdditiveHaarMeasure F)
    (f : (Fin d → F) → ℂ) (y : Fin d → F) :
    rowFourierIntegral (ψ.scale (-1)) ν d (fun x => conj (f x)) y =
      conj (rowFourierIntegral ψ ν d f y) := by
  unfold rowFourierIntegral
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, UnitaryAdditiveCharacter.scale_neg_one_complex]

theorem IsRowFourierPair.conj {ψ : UnitaryAdditiveCharacter F} {ν : AdditiveHaarMeasure F}
    {Φ Φhat : SchwartzBruhat (Fin d → F)} (h : IsRowFourierPair ψ ν Φ Φhat) :
    IsRowFourierPair (ψ.scale (-1)) ν (conjSchwartzBruhat Φ) (conjSchwartzBruhat Φhat) := by
  intro y
  rw [conjSchwartzBruhat_apply, h y]
  exact (rowFourierIntegral_conj ψ ν Φ y).symm

end Fourier

/-! ### Coefficient models of conjugate functionals -/

section Models

variable {G : Type*} [Group G] {N : Subgroup G} {θ θ' : N →* ℂˣ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

theorem exists_conj_coefficientModel (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ) (f : (coefficientModel ρ ℓ).toSubmodule) :
    ∃ f₁ : (coefficientModel (ConjSpace.rep ρ) (conjFunctional hθ ℓ)).toSubmodule,
      ∀ g, f₁.val.val g = conj (f.val.val g) := by
  obtain ⟨f₁, hf₁, h⟩ := exists_conj_mem_coefficientModel hθ ℓ f.property
  exact ⟨⟨f₁, hf₁⟩, h⟩

theorem exists_coefficientModel_of_conj (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ)
    (f₁ : (coefficientModel (ConjSpace.rep ρ) (conjFunctional hθ ℓ)).toSubmodule) :
    ∃ f : (coefficientModel ρ ℓ).toSubmodule, ∀ g, f₁.val.val g = conj (f.val.val g) := by
  obtain ⟨f, hf, h⟩ := exists_mem_coefficientModel_of_conj hθ ℓ f₁.property
  exact ⟨⟨f, hf⟩, h⟩

end Models

section CentralAction

variable {F : Type uF} [Field F] [TopologicalSpace F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [TopologicalSpace F] in
/-- The scalar of `-1` on the conjugate model is the conjugate scalar. -/
theorem HasModelMinusOneScalar.conj {θ θ' : upperUnipotent (n + 1) F →* ℂˣ}
    (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}
    {ℓ : functionals (upperUnipotent (n + 1) F) θ σ} {ζ : ℂˣ}
    (h : HasModelMinusOneScalar σ ℓ ζ) :
    HasModelMinusOneScalar (ConjSpace.rep σ) (conjFunctional hθ ℓ) (conjUnit ζ) := by
  intro f₁ g
  obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj hθ ℓ f₁
  rw [hf, hf, h f g, map_mul, conjUnit_val]

end CentralAction

/-! ### Rational value sets of conjugate models -/

section Values

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] (q : ℕ)
  (ψ : UnitaryAdditiveCharacter F) (abv : AbsoluteValue F ℝ) {n : ℕ}
  [MeasurableSpace (LeftUnipotentQuotient n F)] (μ : Measure (LeftUnipotentQuotient n F))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

theorem equalRankRationalValues_conj
    (π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W)
    (ℓ : glFunctionals ψ n π) (ℓ' : glInverseFunctionals ψ n σ) :
    equalRankRationalValues q (ψ.scale (-1)) abv μ (ConjSpace.rep π) (ConjSpace.rep σ)
        (conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') =
      conjRatFunc '' equalRankRationalValues q ψ abv μ π σ ℓ ℓ' := by
  ext R₁
  constructor
  · rintro ⟨f₁, f₁', Φ₁, hR⟩
    obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
    obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
    refine ⟨conjRatFunc R₁, ⟨f, f', conjSchwartzBruhat Φ₁, ?_⟩, conjRatFunc_conjRatFunc R₁⟩
    exact (hasRationalContinuation_conj_iff (equalRankIntegral_conj abv μ hf hf'
      (fun x => by rw [conjSchwartzBruhat_apply, Complex.conj_conj]))).1 hR
  · rintro ⟨R, ⟨f, f', Φ, hR⟩, rfl⟩
    obtain ⟨f₁, hf⟩ := exists_conj_coefficientModel _ ℓ f
    obtain ⟨f₁', hf'⟩ := exists_conj_coefficientModel _ ℓ' f'
    exact ⟨f₁, f₁', conjSchwartzBruhat Φ, hasRationalContinuation_of_conj
      (equalRankIntegral_conj abv μ hf hf' (conjSchwartzBruhat_apply Φ)) hR⟩

theorem dualEqualRankModelIntegral_conj
    {π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    {ℓ : glFunctionals ψ n π} {ℓ' : glInverseFunctionals ψ n σ}
    {f : (coefficientModel π ℓ).toSubmodule} {f' : (coefficientModel σ ℓ').toSubmodule}
    {f₁ : (coefficientModel (ConjSpace.rep π)
      (conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ)).toSubmodule}
    {f₁' : (coefficientModel (ConjSpace.rep σ)
      (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ')).toSubmodule}
    (hf : ∀ g, f₁.val.val g = conj (f.val.val g)) (hf' : ∀ g, f₁'.val.val g = conj (f'.val.val g))
    {Φ Φ₁ : SchwartzBruhat (Fin (n + 1) → F)} (hΦ : ∀ x, Φ₁ x = conj (Φ x)) (s : ℂ) :
    dualEqualRankModelIntegral (ψ.scale (-1)) abv μ (ConjSpace.rep π) (ConjSpace.rep σ)
        (conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') f₁ f₁' Φ₁ s =
      conj (dualEqualRankModelIntegral ψ abv μ π σ ℓ ℓ' f f' Φ (conj s)) := by
  unfold dualEqualRankModelIntegral
  exact equalRankIntegral_conj (W := firstDualFunction ψ n f.val)
    (W' := secondDualFunction ψ n f'.val) (W₁ := firstDualFunction (ψ.scale (-1)) n f₁.val)
    (W₁' := secondDualFunction (ψ.scale (-1)) n f₁'.val) abv μ (fun _ => hf _)
    (fun _ => hf' _) hΦ s

theorem dualEqualRankRationalValues_conj
    (π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W)
    (ℓ : glFunctionals ψ n π) (ℓ' : glInverseFunctionals ψ n σ) :
    dualEqualRankRationalValues q (ψ.scale (-1)) abv μ (ConjSpace.rep π) (ConjSpace.rep σ)
        (conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') =
      conjRatFunc '' dualEqualRankRationalValues q ψ abv μ π σ ℓ ℓ' := by
  ext R₁
  constructor
  · rintro ⟨f₁, f₁', Φ₁, hR⟩
    obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
    obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
    refine ⟨conjRatFunc R₁, ⟨f, f', conjSchwartzBruhat Φ₁, ?_⟩, conjRatFunc_conjRatFunc R₁⟩
    exact (hasRationalContinuation_conj_iff (dualEqualRankModelIntegral_conj ψ abv μ hf hf'
      (fun x => by rw [conjSchwartzBruhat_apply, Complex.conj_conj]))).1 hR
  · rintro ⟨R, ⟨f, f', Φ, hR⟩, rfl⟩
    obtain ⟨f₁, hf⟩ := exists_conj_coefficientModel _ ℓ f
    obtain ⟨f₁', hf'⟩ := exists_conj_coefficientModel _ ℓ' f'
    exact ⟨f₁, f₁', conjSchwartzBruhat Φ, hasRationalContinuation_of_conj
      (dualEqualRankModelIntegral_conj ψ abv μ hf hf' (conjSchwartzBruhat_apply Φ)) hR⟩

variable [MeasurableSpace F] {r : ℕ}

omit [IsTopologicalRing F] in
theorem unequalRankIntegralAt_conj (j k : ℕ) (hr : r = n + (j + k + 1))
    {ψ ψ' : UnitaryAdditiveCharacter F}
    (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))
    {W : WhittakerFunctions ψ r} {W' : InverseWhittakerFunctions ψ n}
    {W₁ : WhittakerFunctions ψ' r} {W₁' : InverseWhittakerFunctions ψ' n}
    (hW : ∀ g, W₁.val g = conj (W.val g)) (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (s : ℂ) :
    unequalRankIntegralAt j k hr ψ' abv μ ν W₁ W₁' s =
      conj (unequalRankIntegralAt j k hr ψ abv μ ν W W' (conj s)) := by
  subst hr
  exact unequalRankIntegral_conj abv j k μ ν hW hW' s

theorem unequalRankValuesAt_conj (j k : ℕ) (hr : r = n + (j + k + 1))
    (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))
    (π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W)
    (ℓ : glFunctionals ψ r π) (ℓ' : glInverseFunctionals ψ n σ) :
    unequalRankValuesAt j k hr q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π) (ConjSpace.rep σ)
        (conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') =
      conjRatFunc '' unequalRankValuesAt j k hr q ψ abv μ ν π σ ℓ ℓ' := by
  rw [unequalRankValuesAt_eq, unequalRankValuesAt_eq]
  ext R₁
  constructor
  · rintro ⟨f₁, f₁', hR⟩
    obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
    obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
    refine ⟨conjRatFunc R₁, ⟨f, f', ?_⟩, conjRatFunc_conjRatFunc R₁⟩
    exact (hasRationalContinuation_conj_iff (unequalRankIntegralAt_conj abv μ j k hr ν hf hf')).1 hR
  · rintro ⟨R, ⟨f, f', hR⟩, rfl⟩
    obtain ⟨f₁, hf⟩ := exists_conj_coefficientModel _ ℓ f
    obtain ⟨f₁', hf'⟩ := exists_conj_coefficientModel _ ℓ' f'
    exact ⟨f₁, f₁', hasRationalContinuation_of_conj
      (unequalRankIntegralAt_conj abv μ j k hr ν hf hf') hR⟩

theorem dualUnequalRankModelIntegralAt_conj (hnr : n < r) (j k : ℕ) (hr : r = n + (j + k + 1))
    (ν : AdditiveHaarMeasure F)
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    {ℓ : glFunctionals ψ r π} {ℓ' : glInverseFunctionals ψ n σ}
    {f : (coefficientModel π ℓ).toSubmodule} {f' : (coefficientModel σ ℓ').toSubmodule}
    {f₁ : (coefficientModel (ConjSpace.rep π)
      (conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ)).toSubmodule}
    {f₁' : (coefficientModel (ConjSpace.rep σ)
      (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ')).toSubmodule}
    (hf : ∀ g, f₁.val.val g = conj (f.val.val g)) (hf' : ∀ g, f₁'.val.val g = conj (f'.val.val g))
    (s : ℂ) :
    dualUnequalRankModelIntegralAt hnr j k hr (ψ.scale (-1)) abv μ ν (ConjSpace.rep π)
        (ConjSpace.rep σ) (conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') f₁ f₁' s =
      conj (dualUnequalRankModelIntegralAt hnr j k hr ψ abv μ ν π σ ℓ ℓ' f f' (conj s)) := by
  unfold dualUnequalRankModelIntegralAt
  exact unequalRankIntegralAt_conj
    (W := translateWhittaker (ψ.scale (-1)) r (firstDualFunction ψ r f.val) (blockWeylAt n r hnr))
    (W' := secondDualFunction ψ n f'.val)
    (W₁ := translateWhittaker ((ψ.scale (-1)).scale (-1)) r
      (firstDualFunction (ψ.scale (-1)) r f₁.val) (blockWeylAt n r hnr))
    (W₁' := secondDualFunction (ψ.scale (-1)) n f₁'.val) abv μ k j (by omega)
    (rectangularMeasure ν k (n + 1)) (fun _ => hf _) (fun _ => hf' _) s

theorem dualUnequalRankRationalValuesAt_conj (hnr : n < r) (j k : ℕ)
    (hr : r = n + (j + k + 1)) (ν : AdditiveHaarMeasure F)
    (π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W)
    (ℓ : glFunctionals ψ r π) (ℓ' : glInverseFunctionals ψ n σ) :
    dualUnequalRankRationalValuesAt hnr j k hr q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π)
        (ConjSpace.rep σ) (conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ)
        (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') =
      conjRatFunc '' dualUnequalRankRationalValuesAt hnr j k hr q ψ abv μ ν π σ ℓ ℓ' := by
  ext R₁
  constructor
  · rintro ⟨f₁, f₁', hR⟩
    obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
    obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
    refine ⟨conjRatFunc R₁, ⟨f, f', ?_⟩, conjRatFunc_conjRatFunc R₁⟩
    exact (hasRationalContinuation_conj_iff
      (dualUnequalRankModelIntegralAt_conj ψ abv μ hnr j k hr ν hf hf')).1 hR
  · rintro ⟨R, ⟨f, f', hR⟩, rfl⟩
    obtain ⟨f₁, hf⟩ := exists_conj_coefficientModel _ ℓ f
    obtain ⟨f₁', hf'⟩ := exists_conj_coefficientModel _ ℓ' f'
    exact ⟨f₁, f₁', hasRationalContinuation_of_conj
      (dualUnequalRankModelIntegralAt_conj ψ abv μ hnr j k hr ν hf hf') hR⟩

end Values

/-! ### The fixed-functional equations -/

section Equations

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [MeasurableSpace F] {q : ℕ} {ψ : UnitaryAdditiveCharacter F} {abv : AbsoluteValue F ℝ}
  {n r : ℕ} [MeasurableSpace (LeftUnipotentQuotient n F)]
  {μ : Measure (LeftUnipotentQuotient n F)} {ν : AdditiveHaarMeasure F}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {c : ℂˣ} {m : ℤ}

/-- Conjugation of the equal-rank functional equation with fixed functionals. -/
theorem EqualRankEpsilonEquation.conj
    {π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    {ℓ : glFunctionals ψ n π} {ℓ' : glInverseFunctionals ψ n σ}
    (h : EqualRankEpsilonEquation q ψ abv μ ν π σ ℓ ℓ' c m) :
    EqualRankEpsilonEquation q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ)
      (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') (conjUnit c) m := by
  obtain ⟨ζ, P, Pdual, hζ, hP, hPd, hFE⟩ := h
  refine ⟨conjUnit ζ, P.map (starRingEnd ℂ), Pdual.map (starRingEnd ℂ), hζ.conj _,
    hP.conj (equalRankRationalValues_conj q ψ abv μ π σ ℓ ℓ'),
    hPd.conj (dualEqualRankRationalValues_conj q ψ abv μ π σ ℓ ℓ'), fun f₁ f₁' Φ₁ => ?_⟩
  obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
  obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
  obtain ⟨Φhat, R, Rdual, hΦ, hR, hRd, hN⟩ := hFE f f' (conjSchwartzBruhat Φ₁)
  have hΦ₁ : ∀ x, Φ₁ x = conj (conjSchwartzBruhat Φ₁ x) := fun x => by
    rw [conjSchwartzBruhat_apply, Complex.conj_conj]
  refine ⟨conjSchwartzBruhat Φhat, conjRatFunc R, conjRatFunc Rdual, ?_, ?_, ?_, hN.conj⟩
  · simpa only [conjSchwartzBruhat_conjSchwartzBruhat] using IsRowFourierPair.conj hΦ
  · exact hasRationalContinuation_of_conj (equalRankIntegral_conj abv μ hf hf' hΦ₁) hR
  · exact hasRationalContinuation_of_conj
      (dualEqualRankModelIntegral_conj ψ abv μ hf hf' (conjSchwartzBruhat_apply Φhat)) hRd

/-- Conjugation of the unequal-rank functional equation with fixed functionals. -/
theorem UnequalRankEpsilonEquation.conj {hnr : n < r}
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    {ℓ : glFunctionals ψ r π} {ℓ' : glInverseFunctionals ψ n σ}
    (h : UnequalRankEpsilonEquation hnr q ψ abv μ ν π σ ℓ ℓ' c m) :
    UnequalRankEpsilonEquation hnr q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π)
      (ConjSpace.rep σ) (conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ)
      (conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ') (conjUnit c) m := by
  obtain ⟨ζ, P, Pdual, hζ, hall⟩ := h
  refine ⟨conjUnit ζ, P.map (starRingEnd ℂ), Pdual.map (starRingEnd ℂ), hζ.conj _,
    fun j k hr => ?_⟩
  obtain ⟨hP, hPd, hFE⟩ := hall j k hr
  refine ⟨hP.conj (unequalRankValuesAt_conj q ψ abv μ j k hr _ π σ ℓ ℓ'),
    hPd.conj (dualUnequalRankRationalValuesAt_conj q ψ abv μ hnr j k hr ν π σ ℓ ℓ'),
    fun f₁ f₁' => ?_⟩
  obtain ⟨f, hf⟩ := exists_coefficientModel_of_conj _ ℓ f₁
  obtain ⟨f', hf'⟩ := exists_coefficientModel_of_conj _ ℓ' f₁'
  obtain ⟨R, Rdual, hR, hRd, hN⟩ := hFE f f'
  exact ⟨conjRatFunc R, conjRatFunc Rdual,
    hasRationalContinuation_of_conj (unequalRankIntegralAt_conj abv μ j k hr _ hf hf') hR,
    hasRationalContinuation_of_conj
      (dualUnequalRankModelIntegralAt_conj ψ abv μ hnr j k hr ν hf hf') hRd, hN.conj⟩

end Equations

/-! ### Epsilon factors -/

section Relations

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] {n r : ℕ}
  [MeasurableSpace (Langlands.GeneralLinear (n + 1) F)]
  [BorelSpace (Langlands.GeneralLinear (n + 1) F)]
  [MeasurableSpace (upperUnipotent (n + 1) F)] [BorelSpace (upperUnipotent (n + 1) F)]
  [MeasurableSpace (LeftUnipotentQuotient n F)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {q : ℕ} {ψ : UnitaryAdditiveCharacter F} {abv : AbsoluteValue F ℝ}
  {ν : AdditiveHaarMeasure F} {e : ℂˣ × ℤ}

/-- `ε(s, π̄ × σ̄, ψ⁻¹)` is the conjugate of `ε(s, π × σ, ψ)` in equal rank. -/
theorem IsEqualRankEpsilonFactor.conj
    {π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    (h : IsEqualRankEpsilonFactor q ψ abv ν π σ e) :
    IsEqualRankEpsilonFactor q (ψ.scale (-1)) abv ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjUnit e.1, e.2) := by
  obtain ⟨hmeas, ⟨ℓ, hℓ⟩, ⟨ℓ', hℓ'⟩, hall⟩ := h
  refine ⟨hmeas,
    ⟨conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ,
      (conjFunctional_val_ne_zero_iff _ ℓ).2 hℓ⟩,
    ⟨conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ',
      (conjFunctional_val_ne_zero_iff _ ℓ').2 hℓ'⟩, ?_⟩
  intro hinv μ hμ ℓ₁ ℓ₁' h₁ h₁'
  obtain ⟨ℓ, rfl⟩ := exists_conjFunctional_eq (standardCharacter_scale_neg_one_apply ψ n) ℓ₁
  obtain ⟨ℓ', rfl⟩ :=
    exists_conjFunctional_eq (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ₁'
  exact (@hall hinv μ hμ ℓ ℓ' ((conjFunctional_val_ne_zero_iff _ ℓ).1 h₁)
    ((conjFunctional_val_ne_zero_iff _ ℓ').1 h₁')).conj

/-- `ε(s, π̄ × σ̄, ψ⁻¹)` is the conjugate of `ε(s, π × σ, ψ)` in unequal rank. -/
theorem IsUnequalRankEpsilonFactor.conj {hnr : n < r}
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    (h : IsUnequalRankEpsilonFactor hnr q ψ abv ν π σ e) :
    IsUnequalRankEpsilonFactor hnr q (ψ.scale (-1)) abv ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjUnit e.1, e.2) := by
  obtain ⟨hmeas, ⟨ℓ, hℓ⟩, ⟨ℓ', hℓ'⟩, hall⟩ := h
  refine ⟨hmeas,
    ⟨conjFunctional (standardCharacter_scale_neg_one_apply ψ r) ℓ,
      (conjFunctional_val_ne_zero_iff _ ℓ).2 hℓ⟩,
    ⟨conjFunctional (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ',
      (conjFunctional_val_ne_zero_iff _ ℓ').2 hℓ'⟩, ?_⟩
  intro hinv μ hμ ℓ₁ ℓ₁' h₁ h₁'
  obtain ⟨ℓ, rfl⟩ := exists_conjFunctional_eq (standardCharacter_scale_neg_one_apply ψ r) ℓ₁
  obtain ⟨ℓ', rfl⟩ :=
    exists_conjFunctional_eq (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ₁'
  exact (@hall hinv μ hμ ℓ ℓ' ((conjFunctional_val_ne_zero_iff _ ℓ).1 h₁)
    ((conjFunctional_val_ne_zero_iff _ ℓ').1 h₁')).conj

/-- Conjugation of the pair epsilon factor, for either rank order. -/
theorem IsPairEpsilonFactor.conj
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    (h : IsPairEpsilonFactor q ψ abv ν π σ e) :
    IsPairEpsilonFactor q (ψ.scale (-1)) abv ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjUnit e.1, e.2) := by
  by_cases hnr : n < r
  · rw [isPairEpsilonFactor_of_lt hnr] at h ⊢
    exact h.conj
  · by_cases hrn : r = n
    · subst hrn
      rw [isPairEpsilonFactor_self] at h ⊢
      exact h.conj
    · exact absurd h (not_isPairEpsilonFactor_of_lt (by omega))

end Relations

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem IsPadicPairEpsilonFactor.conj {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier}
    {r n : ℕ} {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) W} {e : ℂˣ × ℤ}
    (h : IsPadicPairEpsilonFactor F ψ ν π σ e) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.valuativeRel
    letI := F.canonicalTopologicalData.localField
    IsPadicPairEpsilonFactor F (ψ.scale (-1)) ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjUnit e.1, e.2) := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel (Langlands.GeneralLinear (n + 1) F.Carrier)
  let : BorelSpace (Langlands.GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (upperUnipotent (n + 1) F.Carrier)
  let : BorelSpace (upperUnipotent (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (LeftUnipotentQuotient n F.Carrier)
  exact IsPairEpsilonFactor.conj h

theorem IsPadicSymmetricEpsilonFactor.conj {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier}
    {r n : ℕ} {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) W} {e : ℂˣ × ℤ}
    (h : IsPadicSymmetricEpsilonFactor F ψ ν π σ e) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.valuativeRel
    letI := F.canonicalTopologicalData.localField
    IsPadicSymmetricEpsilonFactor F (ψ.scale (-1)) ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (conjUnit e.1, e.2) := by
  unfold IsPadicSymmetricEpsilonFactor at h ⊢
  split_ifs at h ⊢
  · exact h.conj
  · exact h.conj

end Padic

end Langlands.RankinSelberg
