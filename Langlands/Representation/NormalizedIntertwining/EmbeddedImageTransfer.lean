import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.CompactChartRange

/-!
# Images of composed operators through embedded induced representations

Let `X`, `Y`, `Z` present families `I(π₀) → I(π₁) → I(π₂)` with `Z = Y ∘ X` (cleared),
and let `E_k : I(J_k) → I(π_k)` (`k = 1, 2`) act on compact restrictions by fixed chart maps
`e_k`, with `E₁` injective. Suppose the numerator of `X` takes values in the image of `E₁`,
and `Y` restricted along `E₁` is a family `M` on the `J`-level transported by `E₂`, up to
regular scalars `a` and `b`. If at `t₀` the families `X`, `Z`, `M` are regular, `a(t₀)` and
`b(t₀)` are nonzero, the value of `X` covers the image of `E₁` and the value of `M` is
surjective, then the value of `Z` at `t₀` covers the image of `E₂`, and the numerator of `Z`
takes values in the image of `E₂` at every parameter.
-/

noncomputable section

open Filter

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}


section Move

variable {ι : Type} [Fintype ι] {B₀ B₁ B₂ C₁ C₂ : BlockShape N}
  {π₀ : Blocks.{uF, uV} T B₀} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {J₁ : Blocks.{uF, uV} T C₁} {J₂ : Blocks.{uF, uV} T C₂}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ}
  {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ} {μ₁ : (ι → ℂ) → Fin C₁.length → ℂ}
  {μ₂ : (ι → ℂ) → Fin C₂.length → ℂ}

omit [Fintype ι] in
/-- A linear left inverse of a constant chart map on the compact restrictions. -/
theorem exists_chart_leftInverse (E : ∀ t, InducedMap T C₁ J₁ (μ₁ t) π₁ (θ₁ t))
    (e : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T B₁ π₁)
    (he : ∀ t f, compactRestriction (E t f) = e (compactRestriction f))
    (hE : ∀ t, Function.Injective (E t)) :
    ∃ l : CompactChart T B₁ π₁ →ₗ[ℂ] CompactChart T C₁ J₁,
      ∀ ψ ∈ chartRange T C₁ J₁, l (e ψ) = ψ := by
  classical
  let W := chartRange T C₁ J₁
  have hinj : LinearMap.ker (e.comp W.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun ψ ψ' h => ?_
    obtain ⟨g, hg⟩ := exists_compactRestriction_eq ψ.2 (μ₁ 0)
    obtain ⟨g', hg'⟩ := exists_compactRestriction_eq ψ'.2 (μ₁ 0)
    have hEg : E 0 g = E 0 g' := by
      apply compactRestriction_injective
      rw [he, he, hg, hg']
      exact h
    apply Subtype.ext
    rw [← hg, ← hg', hE 0 hEg]
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨W.subtype.comp l, fun ψ hψ => ?_⟩
  have h := LinearMap.congr_fun hl ⟨ψ, hψ⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at h ⊢
  rw [h]

private theorem isEntire_continuous {c : (ι → ℂ) → ℂ} (hc : IsEntire c) : Continuous c :=
  continuousOn_univ.mp hc.continuousOn

set_option maxHeartbeats 1000000 in
/-- The move: the value of `Z = Y ∘ X` at `t₀` covers the image of `E₂`, and the numerator
of `Z` takes values in the image of `E₂` at every parameter. -/
theorem embeddedImage_transfer
    (X : RationalFamily π₀ π₁ θ₀ θ₁) (Y : RationalFamily π₁ π₂ θ₁ θ₂)
    (Z : RationalFamily π₀ π₂ θ₀ θ₂) (M : RationalFamily J₁ J₂ μ₁ μ₂)
    (E₁ : ∀ t, InducedMap T C₁ J₁ (μ₁ t) π₁ (θ₁ t))
    (e₁ : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T B₁ π₁)
    (he₁ : ∀ t f, compactRestriction (E₁ t f) = e₁ (compactRestriction f))
    (hE₁ : ∀ t, Function.Injective (E₁ t))
    (E₂ : ∀ t, InducedMap T C₂ J₂ (μ₂ t) π₂ (θ₂ t))
    (e₂ : CompactChart T C₂ J₂ →ₗ[ℂ] CompactChart T B₂ π₂)
    (he₂ : ∀ t f, compactRestriction (E₂ t f) = e₂ (compactRestriction f))
    (a b : RegularFunction T ι)
    (hcoc : ∀ t, Z.denAt t • (Y.num t).comp (X.num t) = (X.denAt t * Y.denAt t) • Z.num t)
    (hmove : ∀ t, (regularEval T a t * Y.denAt t) • (E₂ t).comp (M.num t) =
      (regularEval T b t * M.denAt t) • (Y.num t).comp (E₁ t))
    (hrange : ∀ t f, ∃ g, X.num t f = E₁ t g)
    {t₀ : ι → ℂ} (hX : X.IsRegularAt t₀) (hZ : Z.IsRegularAt t₀) (hM : M.IsRegularAt t₀)
    (ha : regularEval T a t₀ ≠ 0) (hb : regularEval T b t₀ ≠ 0)
    (hMs : Function.Surjective (M.value t₀))
    (hinv : ∀ g, ∃ f, X.value t₀ f = E₁ t₀ g) :
    (∀ t f, ∃ g, Z.num t f = E₂ t g) ∧ (∀ g, ∃ f, Z.value t₀ f = E₂ t₀ g) := by
  obtain ⟨l₁, hl₁⟩ := exists_chart_leftInverse E₁ e₁ he₁ hE₁
  -- the chart of a preimage under `E₁`
  have hpre (t : ι → ℂ) (f : induced T B₀ π₀ (θ₀ t)) (g : induced T C₁ J₁ (μ₁ t))
      (hfg : X.num t f = E₁ t g) :
      compactRestriction g = l₁ (X.chartNumerator (parameterPoint T t) (compactRestriction f)) := by
    rw [← X.chart, hfg, he₁, hl₁ _ (compactRestriction_mem_chartRange g)]
  -- the cleared identity where `Y` has a nonzero denominator
  have hstar (t : ι → ℂ) (hY : Y.denAt t ≠ 0) (f : induced T B₀ π₀ (θ₀ t))
      (g : induced T C₁ J₁ (μ₁ t)) (hfg : X.num t f = E₁ t g) :
      (regularEval T a t * Z.denAt t) • E₂ t (M.num t g) =
        (regularEval T b t * M.denAt t * X.denAt t) • Z.num t f := by
    have h1 := DFunLike.congr_fun (hcoc t) f
    have h2 := DFunLike.congr_fun (hmove t) g
    simp only [Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply] at h1 h2
    rw [hfg] at h1
    apply smul_right_injective _ hY
    dsimp only
    generalize E₂ t (M.num t g) = P at h2 ⊢
    generalize Y.num t (E₁ t g) = Q at h1 h2
    generalize Z.num t f = R at h1 ⊢
    linear_combination (norm := module) Z.denAt t • h2 + (regularEval T b t * M.denAt t) • h1
  -- the chart identity at every parameter
  have hchart (φ : CompactChart T B₀ π₀) (hφ : φ ∈ chartRange T B₀ π₀) (t : ι → ℂ) :
      (regularEval T a t * Z.denAt t) • e₂ (M.chartNumerator (parameterPoint T t)
          (l₁ (X.chartNumerator (parameterPoint T t) φ))) =
        (regularEval T b t * M.denAt t * X.denAt t) •
          Z.chartNumerator (parameterPoint T t) φ := by
    let Φ : (ι → ℂ) → CompactChart T B₂ π₂ := fun t =>
      (regularEval T a t * Z.denAt t) • e₂ (M.chartNumerator (parameterPoint T t)
          (l₁ (X.chartNumerator (parameterPoint T t) φ))) -
        (regularEval T b t * M.denAt t * X.denAt t) •
          Z.chartNumerator (parameterPoint T t) φ
    have hΦ : IsEntireFamily Φ := by
      have hXl := (X.isEntireFamily_chartNumerator φ).map l₁
      have hM' := M.isEntireFamily_chartNumerator_comp (ContinuousLinearMap.id ℂ (ι → ℂ)) hXl
      have hM'' : IsEntireFamily (fun t => M.chartNumerator (parameterPoint T t)
          (l₁ (X.chartNumerator (parameterPoint T t) φ))) := hM'
      have ha' : IsEntire (fun t => regularEval T a t * Z.denAt t) :=
        (isEntire_regularEval T a).mul (isEntire_regularEval T Z.den)
      have hb' : IsEntire (fun t => regularEval T b t * M.denAt t * X.denAt t) :=
        ((isEntire_regularEval T b).mul (isEntire_regularEval T M.den)).mul
          (isEntire_regularEval T X.den)
      exact ((hM''.map e₂).smul ha').sub ((Z.isEntireFamily_chartNumerator φ).smul hb')
    have hopen : IsOpen {t : ι → ℂ | Y.denAt t ≠ 0} :=
      isOpen_ne_fun (isEntire_continuous (isEntire_regularEval T Y.den)) continuous_const
    obtain ⟨tY, htY⟩ := Y.den_ne_zero
    have hzero := hΦ.eq_zero_of_eqOn_open hopen ⟨tY, htY⟩ (fun u hu => by
      obtain ⟨f, hf⟩ := exists_compactRestriction_eq hφ (θ₀ u)
      obtain ⟨g, hg⟩ := hrange u f
      have h := congrArg compactRestriction (hstar u hu f g hg)
      rw [map_smul, map_smul, he₂, M.chart, hpre u f g hg, Z.chart, hf] at h
      exact sub_eq_zero.mpr h) t
    exact sub_eq_zero.mp hzero
  -- the section identity at every parameter
  have hstar' (t : ι → ℂ) (f : induced T B₀ π₀ (θ₀ t)) (g : induced T C₁ J₁ (μ₁ t))
      (hfg : X.num t f = E₁ t g) :
      (regularEval T a t * Z.denAt t) • E₂ t (M.num t g) =
        (regularEval T b t * M.denAt t * X.denAt t) • Z.num t f := by
    apply compactRestriction_injective
    rw [map_smul, map_smul, he₂, M.chart, hpre t f g hfg, Z.chart]
    exact hchart _ (compactRestriction_mem_chartRange f) t
  refine ⟨fun t f => ?_, fun g₂ => ?_⟩
  · -- values in the image of `E₂` at every parameter
    let V := Submodule.map e₂ (chartRange T C₂ J₂)
    have hmem (φ : CompactChart T B₀ π₀) (hφ : φ ∈ chartRange T B₀ π₀) (u : ι → ℂ) :
        Z.chartNumerator (parameterPoint T u) φ ∈ V := by
      have hopen : IsOpen {u : ι → ℂ |
          regularEval T b u * M.denAt u * X.denAt u ≠ 0} :=
        isOpen_ne_fun (isEntire_continuous (((isEntire_regularEval T b).mul
          (isEntire_regularEval T M.den)).mul (isEntire_regularEval T X.den))) continuous_const
      have hne : regularEval T b t₀ * M.denAt t₀ * X.denAt t₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hb hM) hX
      have hq := ((Z.isEntireFamily_chartNumerator φ).map V.mkQ).eq_zero_of_eqOn_open hopen
        ⟨t₀, hne⟩ (fun w hw => by
          have hw' : regularEval T b w * M.denAt w * X.denAt w ≠ 0 := hw
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [(eq_inv_smul_iff₀ hw').mpr (hchart φ hφ w).symm]
          refine V.smul_mem _ (V.smul_mem _ (Submodule.mem_map_of_mem ?_))
          obtain ⟨f, hf⟩ := exists_compactRestriction_eq hφ (θ₀ w)
          obtain ⟨g, hg⟩ := hrange w f
          rw [← hf, ← hpre w f g hg, ← M.chart]
          exact compactRestriction_mem_chartRange _) u
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hq
    obtain ⟨ψ, hψ, hψe⟩ := hmem _ (compactRestriction_mem_chartRange f) t
    obtain ⟨g, hg⟩ := exists_compactRestriction_eq hψ (μ₂ t)
    refine ⟨g, compactRestriction_injective _ ?_⟩
    rw [Z.chart, he₂, hg, hψe]
  · -- the value at `t₀` covers the image of `E₂`
    obtain ⟨g₁, hg₁⟩ := hMs g₂
    obtain ⟨f₁, hf₁⟩ := hinv g₁
    have hXd : X.denAt t₀ ≠ 0 := hX
    have hMd : M.denAt t₀ ≠ 0 := hM
    have hZd : Z.denAt t₀ ≠ 0 := hZ
    have hXn : X.num t₀ f₁ = E₁ t₀ (X.denAt t₀ • g₁) := by
      rw [map_smul, ← hf₁]
      simp only [RationalFamily.value, Representation.IntertwiningMap.smul_apply, smul_smul,
        mul_inv_cancel₀ hXd, one_smul]
    have hMn : M.num t₀ g₁ = M.denAt t₀ • g₂ := by
      rw [← hg₁]
      simp only [RationalFamily.value, Representation.IntertwiningMap.smul_apply, smul_smul,
        mul_inv_cancel₀ hMd, one_smul]
    have h := hstar' t₀ f₁ _ hXn
    rw [map_smul, hMn, smul_smul, map_smul] at h
    refine ⟨((regularEval T b t₀) / (regularEval T a t₀)) • f₁, ?_⟩
    simp only [RationalFamily.value, Representation.IntertwiningMap.smul_apply, map_smul]
    have hZn : Z.num t₀ f₁ = ((regularEval T b t₀ * M.denAt t₀ * X.denAt t₀)⁻¹ *
        (regularEval T a t₀ * Z.denAt t₀ * (X.denAt t₀ * M.denAt t₀))) • E₂ t₀ g₂ := by
      rw [← smul_smul, eq_inv_smul_iff₀ (mul_ne_zero (mul_ne_zero hb hMd) hXd), ← h, smul_smul]
    rw [hZn, smul_smul, smul_smul]
    convert one_smul ℂ (E₂ t₀ g₂) using 2
    field_simp

end Move

end Langlands.NormalizedIntertwining
