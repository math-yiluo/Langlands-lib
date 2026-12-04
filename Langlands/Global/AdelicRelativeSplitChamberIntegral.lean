import Langlands.Global.AdelicTwistedPairingSplitIntegral
import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction

/-! # Exponential integrals over a chamber of the relative split component

For a standard parabolic subgroup `P` of a standard parabolic family, the relative positive split
component `B ≅ A_P ∩ G(𝔸)¹` has the coroot coordinates `y = (y_α)_{α ∈ Δ_P}`
(`relativeSplitCoordinatesEquiv`), in which the height of `b ∈ B` is `v(y) = ∑_α y_α α̌_P`
(`relativeSplitVector`). The module `Langlands.Global.AdelicTwistedPairingSplitIntegral` treats
functions supported in a translated orthant `{y_α > c_α}` of these coordinates. This module
treats functions supported in a translated chamber `{β(v(y)) ≥ −M for all β ∈ Δ_P}` and bounded
there by `A e^{∑_β D_β β(v(y)) + ∑_α w_α y_α} (1 + ∑_α |y_α|)^N` with `D_β < 0` and small `w_α`:
their integral over `B` for a Haar measure is finite
(`StandardParabolicFamily.lintegral_relativePositive_chamber_lt_top`).

This is the integral over `A_R^Q` in the convergence, near `ω = 0`, of Lapid's Levi integrals
of square-integrable forms (Lapid 2011, §5.2, p.320). There the exponents of the constant terms
along `R` for the ordinary action of `A_R` are `λ = μ + ρ_R`, with Lapid's normalized exponents
`μ` (§2, (1), p.311). The real parts of the normalized exponents `μ` are negative combinations of
the simple roots (Mœglin–Waldspurger I.4.11, pp.74–77, as used in the proof of Lemma 6, Lapid
2011, §6, p.322). After the shift `ρ_R` cancels against the modulus of the measure, they give the
coefficients `D_β < 0`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global

/-- `(1 + s)^N ≤ δ'^{-N} e^{δ s}` for `s ≥ 0`, `0 < δ' ≤ 1` and `N δ' ≤ δ`. -/
theorem one_add_pow_le_inv_pow_mul_exp {s δ δ' : ℝ} (N : ℕ) (hs : 0 ≤ s) (hδ'0 : 0 < δ')
    (hδ'1 : δ' ≤ 1) (hN : (N : ℝ) * δ' ≤ δ) :
    (1 + s) ^ N ≤ δ'⁻¹ ^ N * Real.exp (δ * s) := by
  have hinv : 1 ≤ δ'⁻¹ := (one_le_inv₀ hδ'0).mpr hδ'1
  have h1 : 1 + s ≤ δ'⁻¹ * (1 + δ' * s) := by
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hδ'0.ne', one_mul]
    linarith
  have h2 : 1 + δ' * s ≤ Real.exp (δ' * s) := by linarith [Real.add_one_le_exp (δ' * s)]
  have h3 : 1 + s ≤ δ'⁻¹ * Real.exp (δ' * s) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ'0.le))
  calc (1 + s) ^ N ≤ (δ'⁻¹ * Real.exp (δ' * s)) ^ N :=
        pow_le_pow_left₀ (by linarith) h3 N
    _ = δ'⁻¹ ^ N * Real.exp ((N : ℝ) * (δ' * s)) := by rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ δ'⁻¹ ^ N * Real.exp (δ * s) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) N)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hN hs

/-- **Exponential integrals over a chamber in linear coordinates.** Let `t` be a linear
endomorphism of `ℝ^κ` with `∑_α |y_α| ≤ c ∑_β |t(y)_β|`, and let `D_β`, `w_α`, `ε ≥ 0` be real
numbers with `|w_α| ≤ ε` and `D_β + ε c < 0`. Then
`∫_{t(y)_β ≥ −M} A e^{∑_β D_β t(y)_β + ∑_α w_α y_α} (1 + ∑_α |y_α|)^N dy < ∞`.

Proof: on the domain the integrand is at most a constant times
`e^{∑_β (D_β t_β + k |t_β|)}` with `D_β + k < 0`, the polynomial being absorbed by a small
exponential; `t` is a linear isomorphism, so Lebesgue measure in the coordinates `t` is a
multiple of Lebesgue measure, and the integral over the orthant `t_β > −M − 1` is finite
(`lintegral_orthant_exp_abs_lt_top`). -/
theorem lintegral_chamber_exp_lt_top {κ : Type*} [Fintype κ]
    (t : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) {cs : ℝ} (hcs : 0 ≤ cs)
    (hY : ∀ y, ∑ α, |y α| ≤ cs * ∑ β, |t y β|)
    (D w : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ α, |w α| ≤ ε) (hD : ∀ β, D β + ε * cs < 0)
    (M₀ A : ℝ) (N : ℕ) :
    ∫⁻ y : κ → ℝ, {y : κ → ℝ | ∀ β, -M₀ ≤ t y β}.indicator
      (fun y => ENNReal.ofReal (A * Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) *
        (1 + ∑ α, |y α|) ^ N)) y < ∞ := by
  classical
  -- a uniform gap
  obtain ⟨g, hg0, hg⟩ : ∃ g > (0 : ℝ), ∀ β, D β + ε * cs + g ≤ 0 := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨1, one_pos, fun β => isEmptyElim β⟩
    · obtain ⟨β₀, -, hβ₀⟩ := Finset.exists_max_image Finset.univ (fun β => D β + ε * cs)
        Finset.univ_nonempty
      refine ⟨-(D β₀ + ε * cs), by linarith [hD β₀], fun β => ?_⟩
      linarith [hβ₀ β (Finset.mem_univ β)]
  set δ : ℝ := g / (2 * (cs + 1)) with hδ
  have hcs1 : 0 < 2 * (cs + 1) := by linarith
  have hδ0 : 0 < δ := div_pos hg0 hcs1
  have hδcs : δ * cs ≤ g / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ hcs1 two_pos]
    nlinarith
  set δ' : ℝ := min 1 (δ / ((N : ℝ) + 1)) with hδ'
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hδ'0 : 0 < δ' := lt_min one_pos (div_pos hδ0 hN1)
  have hδ'1 : δ' ≤ 1 := min_le_left _ _
  have hNδ' : (N : ℝ) * δ' ≤ δ := by
    have h1 : δ' ≤ δ / ((N : ℝ) + 1) := min_le_right _ _
    have h2 : (N : ℝ) * δ' ≤ (N : ℝ) * (δ / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    have h3 : (N : ℝ) * (δ / ((N : ℝ) + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hN1]
      nlinarith
    exact h2.trans h3
  set k : ℝ := (ε + δ) * cs with hk
  have hk0 : 0 ≤ k := mul_nonneg (by linarith) hcs
  have hDk : ∀ β, D β + k < 0 := fun β => by
    have := hg β
    rw [hk]
    nlinarith
  -- `t` is a linear isomorphism
  have hinj : Function.Injective t := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h := hY y
    rw [hy] at h
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at h
    funext α
    have h0 : |y α| ≤ 0 :=
      (Finset.single_le_sum (fun α _ => abs_nonneg (y α)) (Finset.mem_univ α)).trans h
    exact abs_nonpos_iff.mp h0
  let tE : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.ofInjectiveEndo t hinj
  have htE : ∀ y, tE y = t y := fun y => rfl
  let tc : (κ → ℝ) ≃L[ℝ] (κ → ℝ) := tE.toContinuousLinearEquiv
  let em : (κ → ℝ) ≃ᵐ (κ → ℝ) := tc.toHomeomorph.toMeasurableEquiv
  have hem : ∀ y, em y = t y := fun y => rfl
  set μ' : Measure (κ → ℝ) := Measure.map em volume with hμ'def
  have hHaar : μ'.IsAddHaarMeasure :=
    ContinuousLinearEquiv.isAddHaarMeasure_map tc (volume : Measure (κ → ℝ))
  have hμ' : μ' = Measure.addHaarScalarFactor μ' volume • (volume : Measure (κ → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  -- the majorant in the coordinates `t`
  let h : (κ → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (|A| * δ'⁻¹ ^ N) *
    {x : κ → ℝ | ∀ β, -M₀ - 1 < x β}.indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ β, (D β * x β + k * |x β|)))) x
  have hfin : ∫⁻ x, h x < ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_orthant_exp_abs_lt_top D (fun _ => -M₀ - 1) (fun _ => k) (fun _ => hk0) hDk)
  have hbound : ∀ y : κ → ℝ, {y : κ → ℝ | ∀ β, -M₀ ≤ t y β}.indicator
      (fun y => ENNReal.ofReal (A * Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) *
        (1 + ∑ α, |y α|) ^ N)) y ≤ h (em y) := by
    intro y
    by_cases hy : ∀ β, -M₀ ≤ t y β
    · have hy' : em y ∈ {x : κ → ℝ | ∀ β, -M₀ - 1 < x β} := fun β => by
        rw [hem]
        linarith [hy β]
      rw [indicator_of_mem (show y ∈ {y : κ → ℝ | ∀ β, -M₀ ≤ t y β} from hy)]
      simp only [h]
      rw [indicator_of_mem hy', ← ENNReal.ofReal_mul (by positivity), hem]
      apply ENNReal.ofReal_le_ofReal
      set Y := ∑ α, |y α| with hYdef
      set Tt := ∑ β, |t y β| with hTdef
      have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hwy : ∑ α, w α * y α ≤ ε * Y := by
        rw [hYdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        calc w α * y α ≤ |w α * y α| := le_abs_self _
          _ = |w α| * |y α| := abs_mul _ _
          _ ≤ ε * |y α| := mul_le_mul_of_nonneg_right (hw α) (abs_nonneg _)
      have hpoly := one_add_pow_le_inv_pow_mul_exp N hY0 hδ'0 hδ'1 hNδ'
      have hYT : (ε + δ) * Y ≤ k * Tt := by
        rw [hk, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hY y) (by linarith)
      have hsum : ∑ β, (D β * t y β + k * |t y β|) = ∑ β, D β * t y β + k * Tt := by
        rw [Finset.sum_add_distrib, hTdef, Finset.mul_sum]
      rw [hsum]
      have hexp : Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) * Real.exp (δ * Y) ≤
          Real.exp (∑ β, D β * t y β + k * Tt) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hpos : 0 ≤ Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) := (Real.exp_pos _).le
      have hinvN : 0 ≤ δ'⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hδ'0.le) N
      calc A * Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) * (1 + Y) ^ N
          ≤ |A| * Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) * (1 + Y) ^ N := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hpos)
              (pow_nonneg (by linarith) N)
        _ ≤ |A| * Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) *
              (δ'⁻¹ ^ N * Real.exp (δ * Y)) :=
            mul_le_mul_of_nonneg_left hpoly (mul_nonneg (abs_nonneg A) hpos)
        _ = |A| * δ'⁻¹ ^ N *
              (Real.exp (∑ β, D β * t y β + ∑ α, w α * y α) * Real.exp (δ * Y)) := by ring
        _ ≤ |A| * δ'⁻¹ ^ N * Real.exp (∑ β, D β * t y β + k * Tt) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg A) hinvN)
    · rw [indicator_of_notMem (show y ∉ {y : κ → ℝ | ∀ β, -M₀ ≤ t y β} from hy)]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [← lintegral_map_equiv h em, ← hμ'def, hμ', lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin

namespace StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus ArthurTruncation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

/-- The root coordinates `t_β(y) = β(v(y))`, `β ∈ Δ_P`, of the vector `v(y) = ∑_α y_α α̌_P` with
coroot coordinates `y`. -/
def relativeSplitRootCoordinates :
    (fam.relativeSimpleRoots J → ℝ) →ₗ[ℝ] (fam.relativeSimpleRoots J → ℝ) :=
  LinearMap.pi fun β => (eval fam.T (β : characterLattice fam.T)).comp (fam.relativeSplitVector J)

omit [NumberField F] in
theorem relativeSplitRootCoordinates_apply (y : fam.relativeSimpleRoots J → ℝ)
    (β : fam.relativeSimpleRoots J) :
    fam.relativeSplitRootCoordinates J y β =
      eval fam.T (β : characterLattice fam.T) (fam.relativeSplitVector J y) :=
  rfl

omit [NumberField F] in
/-- The coroot coordinates are bounded by the root coordinates:
`∑_α |y_α| ≤ C ∑_β |β(v(y))|`. -/
theorem exists_sum_abs_le_relativeSplitRootCoordinates :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : fam.relativeSimpleRoots J → ℝ,
      ∑ α, |y α| ≤ C * ∑ β, |fam.relativeSplitRootCoordinates J y β| := by
  classical
  obtain ⟨C, hC, h⟩ := fam.exists_sum_abs_le_of_relativeSplitVector J
  refine ⟨C, hC, fun y => h y _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun β hβ hβJ => ?_⟩
  have hmem : β ∈ fam.relativeSimpleRoots J := by
    unfold relativeSimpleRoots
    exact Finset.mem_filter.mpr ⟨(mem_simpleFinset _ _).mpr hβ, hβJ⟩
  have hle := Finset.single_le_sum
    (f := fun β' : fam.relativeSimpleRoots J => |fam.relativeSplitRootCoordinates J y β'|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨β, hmem⟩)
  exact hle

/-- **Finiteness of exponential integrals over a chamber of the relative split component.**
Let `D_β < 0` for `β ∈ Δ_P`. There is `ε > 0` such that for all `w` with `|w_α| ≤ ε`, all `M`,
`A`, `N`, every Haar measure `da` on the relative positive split component `B` of `P` and every
function `Ψ ≥ 0` on `B` which, in the coroot coordinates `y = y(b)`, vanishes unless
`β(v(y)) ≥ −M` for all `β ∈ Δ_P` and is at most
`A e^{∑_β D_β β(v(y)) + ∑_α w_α y_α} (1 + ∑_α |y_α|)^N` there, `∫_B Ψ(b) db < ∞`. -/
theorem lintegral_relativePositive_chamber_lt_top (D : fam.relativeSimpleRoots J → ℝ)
    (hD : ∀ β, D β < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : fam.relativeSimpleRoots J → ℝ, (∀ α, |w α| ≤ ε) →
      ∀ (M₀ A : ℝ) (N : ℕ)
        (da : Measure (relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)))
        (_ : da.IsHaarMeasure)
        (Ψ : relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J) → ℝ≥0∞),
        (∀ b, Ψ b ≤ {y : fam.relativeSimpleRoots J → ℝ |
              ∀ β, -M₀ ≤ fam.relativeSplitRootCoordinates J y β}.indicator
            (fun y => ENNReal.ofReal (A *
              Real.exp (∑ β, D β * fam.relativeSplitRootCoordinates J y β + ∑ α, w α * y α) *
              (1 + ∑ α, |y α|) ^ N)) (fam.relativeSplitCoordinatesEquiv J b)) →
        ∫⁻ b, Ψ b ∂da < ∞ := by
  classical
  obtain ⟨C, hC, hY⟩ := fam.exists_sum_abs_le_relativeSplitRootCoordinates J
  obtain ⟨ε, hε, hDε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ β, D β + ε * C < 0 := by
    rcases isEmpty_or_nonempty (fam.relativeSimpleRoots J) with hκ | hκ
    · exact ⟨1, one_pos, fun β => isEmptyElim β⟩
    · obtain ⟨β₀, -, hβ₀⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
      have hC1 : 0 < 2 * (C + 1) := by linarith
      refine ⟨-D β₀ / (2 * (C + 1)), div_pos (by linarith [hD β₀]) hC1, fun β => ?_⟩
      have h1 : -D β₀ / (2 * (C + 1)) * C ≤ -D β₀ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hC1 two_pos]
        nlinarith [hD β₀]
      linarith [hβ₀ β (Finset.mem_univ β), hD β₀]
  refine ⟨ε, hε, fun w hw M₀ A N da hda Ψ hΨ => ?_⟩
  obtain ⟨c', -, hp⟩ := fam.exists_measurePreserving_relativeSplitCoordinatesEquiv J da hda
  have htr : ∫⁻ b, Ψ b ∂da =
      ∫⁻ x, Ψ ((fam.relativeSplitCoordinatesEquiv J).symm x) ∂(c' • (volume : Measure _)) := by
    rw [← hp.lintegral_comp_emb
      (fam.relativeSplitCoordinatesEquiv J).symm.toMeasurableEquiv.measurableEmbedding]
  rw [htr, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (lintegral_chamber_exp_lt_top (fam.relativeSplitRootCoordinates J) hC hY D w hε.le hw hDε
      M₀ A N))
  have h1 := hΨ ((fam.relativeSplitCoordinatesEquiv J).symm x)
  rwa [Homeomorph.apply_symm_apply] at h1

end StandardParabolicFamily

end Langlands.Global
