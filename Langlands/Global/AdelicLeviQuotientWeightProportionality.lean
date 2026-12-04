import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.LeftCosetCompactFactorUnfolding
import Langlands.Global.AdelicSplitCenterHaar

/-! # Weighted integrals over `Γ \ M(𝔸)` are proportional to the integral of the weight

Let `M` be a group over a number field with a central split torus `A` such that
`M(𝔸) = A_M × M(𝔸)¹`, let `Γ` be a discrete subgroup of `M(𝔸)¹`, and let `G₀(x, m)` be a function
of a parameter `x` and `m ∈ M(𝔸)` that is left invariant under `Γ` and under the positive points
of `A`. For a measurable weight `θ` on `ℝⁿ`, composed with coordinates `Y` of
`M(𝔸) / M(𝔸)¹ ≅ A_M ≅ ℝⁿ`, the integral of `θ(Y(m)) G₀(x, m)` over `x` and `Γ \ M(𝔸)` is `∫ θ`
times a constant that does not depend on `θ`. The module proves this in the form: if the
integral converges for one measurable weight `β` with `∫ β = 1`, then it converges for every
measurable integrable weight `Θ` and equals `∫ Θ` times the
integral for `β` (`InducedInnerProductIntegrable.integrable_and_integral_weight_mul`).

In the factorization of `I_Q` through the Levi integral (Lapid 2011, §7, p.324), this compares
an integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)` with a central weight with
`leviTwistedTruncatedInnerProduct`, the weighted full-Levi version of the norm-one Levi integral
(the analogue for `M_Q` of the integral of Lapid 2011, §5.2, p.320). Its weight `β` is arbitrary
in the definition; the factorization statement
`RegularizedTruncatedInnerProductFactorizationStatement` assumes `∫ β = 1`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.InducedInnerProductIntegrable

/-! ### Products of a function and a weight -/

/-- If `β(b) g(z)` is integrable on `Z × B` and `∫ β ≠ 0`, then `g` is integrable on `Z`:
`β(b) g` is integrable for almost every `b`, and `β` is not almost everywhere zero. -/
theorem integrable_of_integrable_mul_prod {Z B : Type*} [MeasurableSpace Z]
    [MeasurableSpace B] (ζ : Measure Z) (ν₀ : Measure B) [SFinite ζ] [SFinite ν₀] {g : Z → ℂ}
    {β : B → ℂ} (hβ : Integrable (fun w : Z × B => β w.2 * g w.1) (ζ.prod ν₀))
    (hβ0 : ∫ b, β b ∂ν₀ ≠ 0) : Integrable g ζ := by
  by_contra hg
  refine hβ0 (integral_eq_zero_of_ae ?_)
  filter_upwards [hβ.prod_left_ae] with b hb
  by_contra hb0
  have hb0' : β b ≠ 0 := hb0
  refine hg ((hb.const_mul (β b)⁻¹).congr (Filter.Eventually.of_forall fun z => ?_))
  change (β b)⁻¹ * (β b * g z) = g z
  rw [inv_mul_cancel_left₀ hb0']

/-- Let `g` be a function on `Z` and `β`, `Θ` weights on `B`. If `β(b) g(z)` is integrable on
`Z × B`, `∫ β ≠ 0` and `Θ` is integrable, then `Θ(b) g(z)` is integrable on `Z × B` and its
integral is `∫ Θ / ∫ β` times the integral of `β(b) g(z)`: the function `g` is integrable
(`integrable_of_integrable_mul_prod`), and both integrals are products. -/
theorem integrable_and_integral_mul_prod_of_ratio {Z B : Type*} [MeasurableSpace Z]
    [MeasurableSpace B] (ζ : Measure Z) (ν₀ : Measure B) [SFinite ζ] [SFinite ν₀] {g : Z → ℂ}
    {β Θ : B → ℂ} (hβ : Integrable (fun w : Z × B => β w.2 * g w.1) (ζ.prod ν₀))
    (hβ0 : ∫ b, β b ∂ν₀ ≠ 0) (hΘ : Integrable Θ ν₀) :
    Integrable (fun w : Z × B => Θ w.2 * g w.1) (ζ.prod ν₀) ∧
      ∫ w, Θ w.2 * g w.1 ∂(ζ.prod ν₀) =
        (∫ b, Θ b ∂ν₀) / (∫ b, β b ∂ν₀) * ∫ w, β w.2 * g w.1 ∂(ζ.prod ν₀) := by
  have hg : Integrable g ζ := integrable_of_integrable_mul_prod ζ ν₀ hβ hβ0
  have hmul : ∀ θ : B → ℂ, (fun w : Z × B => θ w.2 * g w.1) = fun w => g w.1 * θ w.2 :=
    fun θ => funext fun w => mul_comm _ _
  refine ⟨by rw [hmul]; exact hg.mul_prod hΘ, ?_⟩
  rw [hmul, hmul, integral_prod_mul, integral_prod_mul]
  field_simp

/-! ### The quotient of `M(𝔸)` by a discrete subgroup of `M(𝔸)¹` -/

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
  (hi : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]
  (I : Type) [Fintype I] (eA : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral a)

/-- **The quotient measure of `Γ \ M(𝔸)` in the coordinates `M(𝔸) = M(𝔸)¹ × A_M`.** Let `Γ'` be a
discrete subgroup of `M(𝔸)¹`, `Γ` its image in `M(𝔸)`, and `μ_M` a Haar measure of `M(𝔸)`. The
quotient measure of `μ_M` on `Γ \ M(𝔸)` is the image under `(n, b) ↦ Γ n b` of the product of the
Haar measure of `M(𝔸)¹`, restricted to the chosen fundamental domain of `Γ'` in `M(𝔸)¹` and
multiplied by the ratio of `μ_M` to the Haar measure of `M(𝔸)`, and the Haar measure of the
positive points of the central split torus `A_M`. -/
theorem discreteQuotientMeasure_eq_map_normOne_positive_of_map_eq
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (Γ' : Subgroup (normOneSubgroup F M)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F M)))
    (hmap : Γ'.map (normOneSubgroup F M).subtype = Γ)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] :
    LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM =
      Measure.map (fun z : normOneSubgroup F M × intrinsicSubgroup F A =>
          LeftCosetSpace.mk Γ ((z.1 : AdelicGroupPoints F M) * positivePointMap F M A a z.2))
        (((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
              (Measure.haar : Measure (normOneSubgroup F M))).restrict
            (LeftCosetSpace.fundamentalDomain Γ' hΓ')).prod
          (normalizedPositiveHaarMeasure F M A a hi I eA hc)) := by
  have := normalizedPositiveHaarMeasure_sigmaFinite F M A a hi I eA hc
  set c : ℝ≥0∞ := ((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) with hcdef
  have hμM : μM = c • (Measure.haar : Measure (AdelicGroupPoints F M)) := by
    rw [hcdef, ← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μM Measure.haar
  have hfun : (fun x : normOneSubgroup F M × intrinsicSubgroup F A =>
      (normOneSubgroup F M).subtype x.1 * positivePointMap F M A a x.2) =
      (fun z : intrinsicSubgroup F A × normOneSubgroup F M =>
        positivePointMap F M A a z.1 * (z.2 : AdelicGroupPoints F M)) ∘ Prod.swap := by
    funext x
    exact ((positivePointMap_commute F M A a hc x.2 (x.1 : AdelicGroupPoints F M)).eq).symm
  have hmeas : Measurable (fun z : intrinsicSubgroup F A × normOneSubgroup F M =>
      positivePointMap F M A a z.1 * (z.2 : AdelicGroupPoints F M)) :=
    (((positivePointMap F M A a).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hμ : Measure.map (fun x : normOneSubgroup F M × intrinsicSubgroup F A =>
      (normOneSubgroup F M).subtype x.1 * positivePointMap F M A a x.2)
      ((c • (Measure.haar : Measure (normOneSubgroup F M))).prod
        (normalizedPositiveHaarMeasure F M A a hi I eA hc)) = μM := by
    have hmeas' : Measurable (fun x : normOneSubgroup F M × intrinsicSubgroup F A =>
        (normOneSubgroup F M).subtype x.1 * positivePointMap F M A a x.2) := by
      rw [hfun]
      exact hmeas.comp measurable_swap
    rw [Measure.prod_smul_left, Measure.map_smul c hmeas'.aemeasurable, hfun,
      ← Measure.map_map hmeas measurable_swap, Measure.prod_swap, hμM]
    congr 1
    exact map_normalizedPositiveHaarMeasure_prod F M A a hi I eA hc
  exact LeftCosetSpace.discreteQuotientMeasure_map_mul_prod (normOneSubgroup F M).subtype
    Subtype.val_injective measurable_subtype_coe (fun b => positivePointMap F M A a b)
    (positivePointMap F M A a).continuous.measurable Γ' Γ hΓ μM _ _ hmap hμ
    (LeftCosetSpace.measurableSet_fundamentalDomain Γ' hΓ')
    (LeftCosetSpace.fundamentalDomain_unique Γ' hΓ')

/-- The previous theorem for a discrete subgroup `Γ` of `M(𝔸)` contained in `M(𝔸)¹`, with `Γ'`
the same subgroup regarded in `M(𝔸)¹`. -/
theorem discreteQuotientMeasure_eq_map_normOne_positive
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (hΓ₁ : ∀ g₀ ∈ Γ, g₀ ∈ normOneSubgroup F M)
    (hΓ' : IsDiscrete ((Γ.comap (normOneSubgroup F M).subtype : Subgroup (normOneSubgroup F M)) :
      Set (normOneSubgroup F M)))
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] :
    LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM =
      Measure.map (fun z : normOneSubgroup F M × intrinsicSubgroup F A =>
          LeftCosetSpace.mk Γ ((z.1 : AdelicGroupPoints F M) * positivePointMap F M A a z.2))
        (((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
              (Measure.haar : Measure (normOneSubgroup F M))).restrict
            (LeftCosetSpace.fundamentalDomain _ hΓ')).prod
          (normalizedPositiveHaarMeasure F M A a hi I eA hc)) := by
  refine discreteQuotientMeasure_eq_map_normOne_positive_of_map_eq a hi I eA hc Γ hΓ _ hΓ' ?_ μM
  refine Subgroup.map_comap_eq_self ?_
  rw [Subgroup.range_subtype]
  exact fun g₀ hg₀ => hΓ₁ g₀ hg₀

include hi eA hc in
/-- **Weighted integrals over `X × Γ \ M(𝔸)` in the coordinates `M(𝔸) = M(𝔸)¹ × A_M`.** Let `κ` be
a finite measure on `X`, `Γ` a discrete subgroup of `M(𝔸)` contained in `M(𝔸)¹`, `μ_M` a Haar
measure of `M(𝔸)`, `f` a map from the positive points of the central split torus `A_M` to `ℝⁿ`,
and `Y : M(𝔸) → ℝⁿ` a measurable function, left invariant under `Γ`, with `Y(n b) = f(b)` for
`n ∈ M(𝔸)¹`. Let `G₀(x, m)` be jointly measurable, left invariant under `Γ` in `m`, with
`G₀(x, n b) = G₀(x, n)` for `n ∈ M(𝔸)¹` and positive points `b`. For a measurable weight `θ` on
`ℝⁿ`, the function `θ(Y(m)) G₀(x, m)` is integrable on `X × Γ \ M(𝔸)` if and only if
`θ(f(b)) G₀(x, n)` is integrable for `x ∈ X`, `n` in the chosen fundamental domain of `Γ` in
`M(𝔸)¹` and positive points `b`, and the two integrals are equal. The measure on `M(𝔸)¹` is the
Haar measure multiplied by the ratio of `μ_M` to the Haar measure of `M(𝔸)`. -/
theorem integrable_iff_and_integral_weight_eq {X : Type} [MeasurableSpace X] (κ : Measure X)
    [IsFiniteMeasure κ]
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (hΓ₁ : ∀ g₀ ∈ Γ, g₀ ∈ normOneSubgroup F M)
    (hΓ' : IsDiscrete ((Γ.comap (normOneSubgroup F M).subtype : Subgroup (normOneSubgroup F M)) :
      Set (normOneSubgroup F M)))
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
    (f : intrinsicSubgroup F A → Fin n → ℝ)
    {Y : AdelicGroupPoints F M → Fin n → ℝ} (hYm : Measurable Y)
    (hYΓ : ∀ g₀ ∈ Γ, ∀ m, Y (g₀ * m) = Y m)
    (hY : ∀ (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      Y ((n₁ : AdelicGroupPoints F M) * positivePointMap F M A a b) = f b)
    {G₀ : X → AdelicGroupPoints F M → ℂ}
    (hGm : Measurable fun z : X × AdelicGroupPoints F M => G₀ z.1 z.2)
    (hGΓ : ∀ x, ∀ g₀ ∈ Γ, ∀ m, G₀ x (g₀ * m) = G₀ x m)
    (hGA : ∀ x (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      G₀ x ((n₁ : AdelicGroupPoints F M) * positivePointMap F M A a b) =
        G₀ x (n₁ : AdelicGroupPoints F M))
    {θ : (Fin n → ℝ) → ℂ} (hθ : Measurable θ) :
    (Integrable (fun z : X × LeftCosetSpace Γ => θ (Y z.2.out) * G₀ z.1 z.2.out)
          (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) ↔
        Integrable (fun w : (X × normOneSubgroup F M) × intrinsicSubgroup F A =>
            θ (f w.2) * G₀ w.1.1 (w.1.2 : AdelicGroupPoints F M))
          ((κ.prod ((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
              (Measure.haar : Measure (normOneSubgroup F M))).restrict
                (LeftCosetSpace.fundamentalDomain _ hΓ'))).prod
            (normalizedPositiveHaarMeasure F M A a hi I eA hc))) ∧
      ∫ z : X × LeftCosetSpace Γ, θ (Y z.2.out) * G₀ z.1 z.2.out
          ∂(κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) =
        ∫ w : (X × normOneSubgroup F M) × intrinsicSubgroup F A,
          θ (f w.2) * G₀ w.1.1 (w.1.2 : AdelicGroupPoints F M)
          ∂((κ.prod ((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
              (Measure.haar : Measure (normOneSubgroup F M))).restrict
                (LeftCosetSpace.fundamentalDomain _ hΓ'))).prod
            (normalizedPositiveHaarMeasure F M A a hi I eA hc)) := by
  have := normalizedPositiveHaarMeasure_sigmaFinite F M A a hi I eA hc
  have := normalizedPositiveHaarMeasure_isHaarMeasure F M A a hi I eA hc
  set νA := normalizedPositiveHaarMeasure F M A a hi I eA hc with hνA
  set μ₁ : Measure (normOneSubgroup F M) :=
    ((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
      (Measure.haar : Measure (normOneSubgroup F M))).restrict
        (LeftCosetSpace.fundamentalDomain _ hΓ')) with hμ₁
  let Φ : normOneSubgroup F M × intrinsicSubgroup F A → LeftCosetSpace Γ := fun z =>
    LeftCosetSpace.mk Γ ((z.1 : AdelicGroupPoints F M) * positivePointMap F M A a z.2)
  have hΦm : Measurable Φ :=
    (LeftCosetSpace.measurable_mk Γ).comp
      (((continuous_subtype_val.comp continuous_fst).mul
        ((positivePointMap F M A a).continuous.comp continuous_snd)).measurable)
  have hquot : LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM = Measure.map Φ (μ₁.prod νA) :=
    discreteQuotientMeasure_eq_map_normOne_positive a hi I eA hc Γ hΓ hΓ₁ hΓ' μM
  -- the product measure on `X × Γ \ M(𝔸)` as an image
  have hmp : MeasurePreserving (Prod.map (id : X → X) Φ) (κ.prod (μ₁.prod νA))
      (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
    rw [hquot]
    exact (MeasurePreserving.id κ).prod ⟨hΦm, rfl⟩
  let e : (X × normOneSubgroup F M) × intrinsicSubgroup F A ≃ᵐ
      X × normOneSubgroup F M × intrinsicSubgroup F A := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((κ.prod μ₁).prod νA) (κ.prod (μ₁.prod νA)) :=
    measurePreserving_prodAssoc κ μ₁ νA
  -- the weighted functions
  have hWm : ∀ θ : (Fin n → ℝ) → ℂ, Measurable θ →
      Measurable (fun z : X × LeftCosetSpace Γ => θ (Y z.2.out) * G₀ z.1 z.2.out) := by
    intro θ hθ
    exact LeftCosetSpace.measurable_out_of_invariant_prod hΓ (fun x m => θ (Y m) * G₀ x m)
      (((hθ.comp hYm).comp measurable_snd).mul hGm)
      (fun x g₀ hg₀ m => by rw [hYΓ g₀ hg₀, hGΓ x g₀ hg₀])
  have hpull : ∀ (θ : (Fin n → ℝ) → ℂ)
      (w : (X × normOneSubgroup F M) × intrinsicSubgroup F A),
      (fun z : X × LeftCosetSpace Γ => θ (Y z.2.out) * G₀ z.1 z.2.out)
        (Prod.map (id : X → X) Φ (e w)) =
      θ (f w.2) * G₀ w.1.1 (w.1.2 : AdelicGroupPoints F M) := by
    intro θ w
    change θ (Y (LeftCosetSpace.mk Γ ((w.1.2 : AdelicGroupPoints F M) *
        positivePointMap F M A a w.2)).out) *
      G₀ w.1.1 (LeftCosetSpace.mk Γ ((w.1.2 : AdelicGroupPoints F M) *
        positivePointMap F M A a w.2)).out = _
    rw [LeftCosetSpace.out_mk_of_invariant Γ (fun m => θ (Y m)) (fun g₀ hg₀ m => by
        rw [hYΓ g₀ hg₀]),
      LeftCosetSpace.out_mk_of_invariant Γ (G₀ w.1.1) (hGΓ w.1.1), hY, hGA]
  have hiff : ∀ θ : (Fin n → ℝ) → ℂ, Measurable θ →
      (Integrable (fun z : X × LeftCosetSpace Γ => θ (Y z.2.out) * G₀ z.1 z.2.out)
          (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) ↔
        Integrable (fun w : (X × normOneSubgroup F M) × intrinsicSubgroup F A =>
          θ (f w.2) * G₀ w.1.1 (w.1.2 : AdelicGroupPoints F M)) ((κ.prod μ₁).prod νA)) := by
    intro θ hθ
    rw [← hmp.integrable_comp (hWm θ hθ).aestronglyMeasurable,
      ← he.integrable_comp_emb e.measurableEmbedding]
    exact integrable_congr (Filter.Eventually.of_forall fun w => hpull θ w)
  have hint : ∀ θ : (Fin n → ℝ) → ℂ, Measurable θ →
      ∫ z : X × LeftCosetSpace Γ, θ (Y z.2.out) * G₀ z.1 z.2.out
          ∂(κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) =
        ∫ w : (X × normOneSubgroup F M) × intrinsicSubgroup F A,
          θ (f w.2) * G₀ w.1.1 (w.1.2 : AdelicGroupPoints F M) ∂((κ.prod μ₁).prod νA) := by
    intro θ hθ
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hWm θ hθ).aestronglyMeasurable,
      ← he.integral_comp']
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => hpull θ w)
  exact ⟨hiff θ hθ, hint θ hθ⟩

include hi eA hc in
/-- **Weighted integrals over `X × Γ \ M(𝔸)` are proportional to the integral of the weight.**
Let `κ` be a finite measure on `X`, `Γ` a discrete subgroup of `M(𝔸)` contained in `M(𝔸)¹`,
`μ_M` a Haar measure of `M(𝔸)`, `f` a homeomorphism of the positive points of the central split
torus `A_M` onto `ℝⁿ` with `f(b b') = f(b) + f(b')`, and `Y : M(𝔸) → ℝⁿ` a measurable function,
left invariant under `Γ`, with `Y(n b) = f(b)` for `n ∈ M(𝔸)¹`. Let `G₀(x, m)` be jointly
measurable, left invariant under `Γ` in `m`, with `G₀(x, n b) = G₀(x, n)` for `n ∈ M(𝔸)¹` and
positive points `b`. If `β(Y(m)) G₀(x, m)` is integrable on `X × Γ \ M(𝔸)` for a measurable
weight `β` on `ℝⁿ` with `∫ β = 1`, then for every measurable integrable weight `Θ` the function
`Θ(Y(m)) G₀(x, m)` is integrable on `X × Γ \ M(𝔸)` and its integral is `∫ Θ` times the integral
of `β(Y(m)) G₀(x, m)`.

Proof: in the coordinates `(x, n, b)`, `m = n b`, both functions are products of `G₀(x, n)` with
a function of `b`, and the image under `f` of the Haar measure of the positive points is a
multiple of Lebesgue measure. -/
theorem integrable_and_integral_weight_mul {X : Type} [MeasurableSpace X] (κ : Measure X)
    [IsFiniteMeasure κ]
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (hΓ₁ : ∀ g₀ ∈ Γ, g₀ ∈ normOneSubgroup F M)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
    (f : intrinsicSubgroup F A ≃ₜ (Fin n → ℝ)) (hf : ∀ b b', f (b * b') = f b + f b')
    {Y : AdelicGroupPoints F M → Fin n → ℝ} (hYm : Measurable Y)
    (hYΓ : ∀ g₀ ∈ Γ, ∀ m, Y (g₀ * m) = Y m)
    (hY : ∀ (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      Y ((n₁ : AdelicGroupPoints F M) * positivePointMap F M A a b) = f b)
    {G₀ : X → AdelicGroupPoints F M → ℂ}
    (hGm : Measurable fun z : X × AdelicGroupPoints F M => G₀ z.1 z.2)
    (hGΓ : ∀ x, ∀ g₀ ∈ Γ, ∀ m, G₀ x (g₀ * m) = G₀ x m)
    (hGA : ∀ x (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      G₀ x ((n₁ : AdelicGroupPoints F M) * positivePointMap F M A a b) =
        G₀ x (n₁ : AdelicGroupPoints F M))
    {β Θ : (Fin n → ℝ) → ℂ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hβ : Integrable (fun z : X × LeftCosetSpace Γ => β (Y z.2.out) * G₀ z.1 z.2.out)
      (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)))
    (hΘm : Measurable Θ) (hΘ : Integrable Θ) :
    Integrable (fun z : X × LeftCosetSpace Γ => Θ (Y z.2.out) * G₀ z.1 z.2.out)
        (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) ∧
      ∫ z : X × LeftCosetSpace Γ, Θ (Y z.2.out) * G₀ z.1 z.2.out
          ∂(κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) =
        (∫ y, Θ y) * ∫ z : X × LeftCosetSpace Γ, β (Y z.2.out) * G₀ z.1 z.2.out
          ∂(κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  have := normalizedPositiveHaarMeasure_sigmaFinite F M A a hi I eA hc
  have := normalizedPositiveHaarMeasure_isHaarMeasure F M A a hi I eA hc
  set νA := normalizedPositiveHaarMeasure F M A a hi I eA hc with hνA
  have hΓ' : IsDiscrete ((Γ.comap (normOneSubgroup F M).subtype :
      Subgroup (normOneSubgroup F M)) : Set (normOneSubgroup F M)) :=
    hΓ.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  set μ₁ : Measure (normOneSubgroup F M) :=
    ((((Measure.haarScalarFactor μM Measure.haar : ℝ≥0) : ℝ≥0∞) •
      (Measure.haar : Measure (normOneSubgroup F M))).restrict
        (LeftCosetSpace.fundamentalDomain _ hΓ')) with hμ₁
  have habs : ∀ θ : (Fin n → ℝ) → ℂ, Measurable θ → _ := fun θ hθ =>
    integrable_iff_and_integral_weight_eq a hi I eA hc κ Γ hΓ hΓ₁ hΓ' μM (fun b => f b) hYm hYΓ hY
      hGm hGΓ hGA hθ
  have hiff := fun θ hθ => (habs θ hθ).1
  have hint := fun θ hθ => (habs θ hθ).2
  -- the image of the Haar measure of the positive points is a multiple of Lebesgue measure
  let := positiveIsTopologicalGroup F A I eA
  have := InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul νA f hf
  set cA : ℝ≥0 := Measure.addHaarScalarFactor (Measure.map f νA) volume with hcA
  have hcApos : 0 < cA := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmap : Measure.map f νA = cA • (volume : Measure (Fin n → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul (Measure.map f νA) volume
  have hintA : ∀ θ : (Fin n → ℝ) → ℂ, ∫ b, θ (f b) ∂νA = (cA : ℂ) * ∫ y, θ y := by
    intro θ
    have h1 : ∫ b, θ (f b) ∂νA = ∫ y, θ y ∂(Measure.map f νA) :=
      (integral_map_equiv f.toMeasurableEquiv θ).symm
    rw [h1, hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hΘA : Integrable (fun b => Θ (f b)) νA := by
    have h1 : Integrable Θ (Measure.map f νA) := by
      rw [hmap]
      exact hΘ.smul_measure_nnreal
    exact (integrable_map_equiv f.toMeasurableEquiv Θ).mp h1
  have hβ0 : ∫ b, β (f b) ∂νA ≠ 0 := by
    rw [hintA β, hβ1, mul_one]
    exact Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hcApos).ne'
  obtain ⟨h1, h2⟩ := integrable_and_integral_mul_prod_of_ratio (κ.prod μ₁) νA
    (g := fun z : X × normOneSubgroup F M => G₀ z.1 (z.2 : AdelicGroupPoints F M))
    (β := fun b => β (f b)) (Θ := fun b => Θ (f b)) ((hiff β hβm).mp hβ) hβ0 hΘA
  refine ⟨(hiff Θ hΘm).mpr h1, ?_⟩
  rw [hint Θ hΘm, hint β hβm, h2, hintA Θ, hintA β, hβ1, mul_one]
  have hcA0 : (cA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hcApos).ne'
  field_simp
  rfl

end Langlands.Global.InducedInnerProductIntegrable
