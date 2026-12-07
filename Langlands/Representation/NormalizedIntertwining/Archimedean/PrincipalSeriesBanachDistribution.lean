import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords
import Langlands.Analysis.FiniteMeasureRepresentation

/-!
# Distributional quotients from Banach extensions of principal-series intertwiners

For `F = ℝ` or `ℂ`, if the principal series `principalSeries F n χ` has the Banach extension
property `PrincipalSeriesBanachExtension F n χ` and its `K`-finite functions map into the smooth
vectors of a jointly continuous Banach representation `R`, then for every continuous functional
`ℓ` the matrix coefficients `g ↦ ℓ(R(g) v)` of the image vectors are given by
`distributionTransform` for finitely many skew-Hermitian words and finite measures on `K`.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

universe uE

variable {F : Type} [RCLike F] {n : ℕ}

/-- The restriction to `K` of the iterated right derivative along a word, as a linear map from
the principal series to continuous functions on `K`. -/
def wordRestriction (χ : ℕ → Fˣ → ℂ) (Xs : List (Matrix (Fin n) (Fin n) F)) :
    principalSeries F n χ →ₗ[ℂ] C(unitaryCompact F n, ℂ) where
  toFun h := ⟨fun k => iteratedRightDerivative F Xs (h : Langlands.GeneralLinear n F → ℂ) k,
    (contMDiff_iteratedRightDerivative h.2.1 Xs).continuous.comp continuous_subtype_val⟩
  map_add' h₁ h₂ := by
    ext k
    simp only [Submodule.coe_add, ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [iteratedRightDerivative_add h₁.2.1 h₂.2.1 Xs]
    rfl
  map_smul' c h := by
    ext k
    simp only [Submodule.coe_smul, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      RingHom.id_apply]
    rw [iteratedRightDerivative_smul h.2.1 c Xs]
    rfl

theorem wordRestriction_apply (χ : ℕ → Fˣ → ℂ) (Xs : List (Matrix (Fin n) (Fin n) F))
    (h : principalSeries F n χ) (k : unitaryCompact F n) :
    wordRestriction χ Xs h k =
      iteratedRightDerivative F Xs (h : Langlands.GeneralLinear n F → ℂ) k := rfl

/-- **Matrix coefficients as distribution transforms.** Under the Banach extension property of
`principalSeries F n χ`, for a `(𝔤, K)`-intertwiner `ι` from its `K`-finite functions into the
smooth vectors of a jointly continuous Banach representation `R` and a continuous functional
`ℓ`, there are finitely many skew-Hermitian words `D_j`, coefficients `c_j` and finite Borel
measures `ν_j` on `K` with `distributionTransform F D c ν w g = ℓ(R(g) ι(w))` for all `K`-finite
`w` and all `g`. -/
theorem exists_distributionTransform_eq {χ : ℕ → Fˣ → ℂ}
    (hext : PrincipalSeriesBanachExtension.{uE} F n χ)
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : Langlands.GeneralLinear n F →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
    (ι : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ]
      DerivativeSmoothVectors (matrixModel F n) R)
    (hι : IsSmoothGKIntertwiner F n R (principalSeriesRep F n χ) (principalSeriesLie F n χ) ι)
    (ℓ : E →L[ℂ] ℂ) :
    letI : MeasurableSpace (unitaryCompact F n) := borel _
    ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
      (ν : Fin r → Measure (unitaryCompact F n)),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      ∀ (w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n))
        (g : Langlands.GeneralLinear n F),
        distributionTransform F D c ν w g =
          ℓ (R g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (ι w))) := by
  classical
  let _ : MeasurableSpace (unitaryCompact F n) := borel _
  have _ : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
  have _ : CompactSpace (unitaryCompact F n) :=
    isCompact_iff_compactSpace.mp CompactWords.isCompact_unitaryCompact
  obtain ⟨T, S, C, hT0, hTg, hTb⟩ := hext E R hR ι hι
  obtain ⟨S', C', -, -, hS', hb'⟩ :=
    CompactWords.exists_compactWordBound_finset (F := F) (N := n) χ S
  let Φ : principalSeries F n χ →ₗ[ℂ] ℂ := ℓ.toLinearMap ∘ₗ T
  have hΦ : ∀ h B, (∀ (i : S') (k : unitaryCompact F n), ‖wordRestriction χ i.1 h k‖ ≤ B) →
      ‖Φ h‖ ≤ (‖ℓ‖ * (C * C')) * B := by
    intro h B hB
    have hS : ∀ Xs ∈ S, ∀ k ∈ unitaryCompact F n,
        ‖iteratedRightDerivative F Xs (h : Langlands.GeneralLinear n F → ℂ) k‖ ≤ C' * B :=
      hb' h h.2 B (fun D hD k hk => hB ⟨D, hD⟩ ⟨k, hk⟩)
    have hTh := hTb h (C' * B) hS
    calc ‖Φ h‖ = ‖ℓ (T h)‖ := rfl
      _ ≤ ‖ℓ‖ * ‖T h‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (C * (C' * B)) := mul_le_mul_of_nonneg_left hTh (norm_nonneg _)
      _ = ‖ℓ‖ * (C * C') * B := by ring
  obtain ⟨ν, hν, hrep⟩ := Langlands.Analysis.FiniteMeasureRepresentation.exists_measures
    (fun i : S' => wordRestriction χ i.1) Φ _ hΦ
  let e := Fintype.equivFin (S' × Fin 4)
  refine ⟨Fintype.card (S' × Fin 4), fun j => (e.symm j).1.1,
    fun j => Langlands.Analysis.FiniteMeasureRepresentation.coeff (e.symm j).2,
    fun j => ν (e.symm j).1 (e.symm j).2, fun j => hν _ _,
    fun j X hX => hS' _ (e.symm j).1.2 X hX, ?_⟩
  intro w g
  have hw : (w : Langlands.GeneralLinear n F → ℂ) ∈ principalSeries F n χ := w.2.1
  let h' : principalSeries F n χ :=
    ⟨Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g w,
      rightTranslation_mem_principalSeries χ hw g⟩
  have hTw : T h' = R g (T ⟨w, hw⟩) := hTg g ⟨w, hw⟩ h' rfl
  rw [← hT0 w, ← hTw]
  change _ = Φ h'
  rw [hrep h']
  simp only [distributionTransform]
  rw [Equiv.sum_comp e.symm (fun p => Langlands.Analysis.FiniteMeasureRepresentation.coeff p.2 *
    ∫ k, iteratedRightDerivative F p.1.1
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g w)
      (k : Langlands.GeneralLinear n F) ∂(ν p.1 p.2)), Fintype.sum_prod_type]
  rfl

/-- **Distributional quotient from a Banach realization.** Let `π` be a block of `GL_n(F)` and
`χ` continuous characters with the Banach extension property. If the matrix coefficients
`g ↦ ℓ(R(g) ι(w))` of a `(𝔤, K)`-intertwiner `ι` into a jointly continuous Banach
representation lie in the `K`-finite functions of `π` and exhaust them, then `π` satisfies the
conclusion of `PrincipalSeriesDistributionQuotientFor`. -/
theorem distributionQuotient_of_realization (π : Block F n) {χ : ℕ → Fˣ → ℂ}
    (hχ : ∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b)
    (hext : PrincipalSeriesBanachExtension.{uE} F n χ)
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : Langlands.GeneralLinear n F →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
    (ι : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ]
      DerivativeSmoothVectors (matrixModel F n) R)
    (hι : IsSmoothGKIntertwiner F n R (principalSeriesRep F n χ) (principalSeriesLie F n χ) ι)
    (ℓ : E →L[ℂ] ℂ)
    (hmem : ∀ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
      (fun g => ℓ (R g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (ι w)))) ∈
        π.KFinite)
    (hsurj : ∀ f ∈ π.KFinite, ∃ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
      (fun g => ℓ (R g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (ι w)))) =
        f) :
    letI : MeasurableSpace (unitaryCompact F n) := borel _
    ∃ χ : ℕ → Fˣ → ℂ,
      (∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b) ∧
      ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
        (ν : Fin r → Measure (unitaryCompact F n)),
        (∀ j, IsFiniteMeasure (ν j)) ∧
        (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
        (∀ f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
          distributionTransform F D c ν f ∈ π.KFinite) ∧
        ∀ f ∈ π.KFinite,
          ∃ f' ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
            distributionTransform F D c ν f' = f := by
  let _ : MeasurableSpace (unitaryCompact F n) := borel _
  obtain ⟨r, D, c, ν, hν, hD, heq⟩ := exists_distributionTransform_eq hext R hR ι hι ℓ
  have hfun : ∀ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
      distributionTransform F D c ν w =
        fun g => ℓ (R g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (ι w))) :=
    fun w => funext (heq w)
  refine ⟨χ, hχ, r, D, c, ν, hν, hD, fun f hf => ?_, fun f hf => ?_⟩
  · rw [show f = ((⟨f, hf⟩ : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n)) :
      Langlands.GeneralLinear n F → ℂ) from rfl, hfun]
    exact hmem _
  · obtain ⟨w, hw⟩ := hsurj f hf
    exact ⟨w, w.2, by rw [hfun w, hw]⟩

end Langlands.NormalizedIntertwining.Archimedean
