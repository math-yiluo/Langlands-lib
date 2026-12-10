import Langlands.Representation.NormalizedIntertwining.EmbeddedImageTransfer
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus

/-!
# Operators between images from factorizations through them

Let `R` and `R'` present two operators on the same induced representation `I(π_a)`, with
`R' = Y ∘ R` (cleared), and suppose both factor as `R = E₁ ∘ D₁`, `R' = E₂ ∘ D₂` through
surjections `D_k : I(π_a) → I(J_k)` and injections `E_k`, all with constant compact-chart maps.
Then `Y ∘ E₁ = den_Y · E₂ ∘ M` for a family `M : I(J₁) → I(J₂)` of surjections with a constant
compact-chart map.
-/

noncomputable section

open Filter

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

/-- A surjective intertwining map whose kernel lies in the kernel of a second one factors the
second one. -/
theorem exists_intertwining_factor {G V W₁ W₂ : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ρ : Representation ℂ G V} {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂}
    (D₁ : ρ.IntertwiningMap σ₁) (D₂ : ρ.IntertwiningMap σ₂) (h₁ : Function.Surjective D₁)
    (hker : ∀ v, D₁ v = 0 → D₂ v = 0) :
    ∃ L : σ₁.IntertwiningMap σ₂, ∀ v, L (D₁ v) = D₂ v := by
  let K := LinearMap.ker D₁.toLinearMap
  have hK : K ≤ LinearMap.ker D₂.toLinearMap := fun v hv => hker v hv
  let e := D₁.toLinearMap.quotKerEquivOfSurjective h₁
  let Lin : W₁ →ₗ[ℂ] W₂ := (K.liftQ D₂.toLinearMap hK).comp e.symm.toLinearMap
  have hLin (v : V) : Lin (D₁ v) = D₂ v := by
    change K.liftQ D₂.toLinearMap hK (e.symm (D₁.toLinearMap v)) = D₂ v
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap (ρ := σ₁) (σ := σ₂) (f := Lin)
    fun g w => ?_, hLin⟩
  obtain ⟨v, rfl⟩ := h₁ w
  rw [← D₁.isIntertwining, hLin, hLin, D₂.isIntertwining]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}

variable {ι : Type} [Fintype ι] {Ba B₁ B₂ C₁ C₂ : BlockShape N}
  {πa : Blocks.{uF, uV} T Ba} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {J₁ : Blocks.{uF, uV} T C₁} {J₂ : Blocks.{uF, uV} T C₂}
  {θa : (ι → ℂ) → Fin Ba.length → ℂ} {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ}
  {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ} {μ₁ : (ι → ℂ) → Fin C₁.length → ℂ}
  {μ₂ : (ι → ℂ) → Fin C₂.length → ℂ}

/-- A family of intertwining maps with one compact-chart map, as a rational family with
denominator `1`. -/
def constantChartFamily (M : ∀ t, InducedMap T C₁ J₁ (μ₁ t) J₂ (μ₂ t))
    (m : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T C₂ J₂)
    (hm : ∀ t g, compactRestriction (M t g) = m (compactRestriction g)) :
    RationalFamily J₁ J₂ μ₁ μ₂ where
  den := 1
  den_ne_zero := ⟨0, by rw [regularEval_one]; exact one_ne_zero⟩
  chartNumerator _ := m
  chartNumerator_polynomial := by
    let := T.topology
    exact Plancherel.UnramifiedOperatorFamily.isPolynomialOperatorOn_const m
  num := M
  chart t g := hm t g

theorem constantChartFamily_denAt (M : ∀ t, InducedMap T C₁ J₁ (μ₁ t) J₂ (μ₂ t))
    (m : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T C₂ J₂)
    (hm : ∀ t g, compactRestriction (M t g) = m (compactRestriction g)) (t : ι → ℂ) :
    (constantChartFamily M m hm).denAt t = 1 :=
  regularEval_one t

theorem constantChartFamily_value (M : ∀ t, InducedMap T C₁ J₁ (μ₁ t) J₂ (μ₂ t))
    (m : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T C₂ J₂)
    (hm : ∀ t g, compactRestriction (M t g) = m (compactRestriction g)) (t : ι → ℂ) :
    (constantChartFamily M m hm).value t = M t := by
  rw [RationalFamily.value, constantChartFamily_denAt, inv_one, one_smul]
  rfl

private theorem isEntire_continuous' {c : (ι → ℂ) → ℂ} (hc : IsEntire c) : Continuous c :=
  continuousOn_univ.mp hc.continuousOn

set_option maxHeartbeats 1000000 in
/-- The merge: from the factorizations of `R` and `R' = Y ∘ R`, a family `M` of surjections
with constant chart and `Y ∘ E₁ = den_Y · E₂ ∘ M`. -/
theorem exists_family_of_factorizations
    (R : RationalFamily πa π₁ θa θ₁) (R' : RationalFamily πa π₂ θa θ₂)
    (Y : RationalFamily π₁ π₂ θ₁ θ₂)
    (E₁ : ∀ t, InducedMap T C₁ J₁ (μ₁ t) π₁ (θ₁ t))
    (e₁ : CompactChart T C₁ J₁ →ₗ[ℂ] CompactChart T B₁ π₁)
    (he₁ : ∀ t f, compactRestriction (E₁ t f) = e₁ (compactRestriction f))
    (E₂ : ∀ t, InducedMap T C₂ J₂ (μ₂ t) π₂ (θ₂ t))
    (e₂ : CompactChart T C₂ J₂ →ₗ[ℂ] CompactChart T B₂ π₂)
    (he₂ : ∀ t f, compactRestriction (E₂ t f) = e₂ (compactRestriction f))
    (hE₂ : ∀ t, Function.Injective (E₂ t))
    (D₁ : ∀ t, InducedMap T Ba πa (θa t) J₁ (μ₁ t))
    (d₁ : CompactChart T Ba πa →ₗ[ℂ] CompactChart T C₁ J₁)
    (hd₁ : ∀ t f, compactRestriction (D₁ t f) = d₁ (compactRestriction f))
    (hD₁ : ∀ t, Function.Surjective (D₁ t))
    (D₂ : ∀ t, InducedMap T Ba πa (θa t) J₂ (μ₂ t))
    (d₂ : CompactChart T Ba πa →ₗ[ℂ] CompactChart T C₂ J₂)
    (hd₂ : ∀ t f, compactRestriction (D₂ t f) = d₂ (compactRestriction f))
    (hD₂ : ∀ t, Function.Surjective (D₂ t))
    (hcoc : ∀ t, R'.denAt t • (Y.num t).comp (R.num t) = (R.denAt t * Y.denAt t) • R'.num t)
    (hfac₁ : ∀ t, R.num t = R.denAt t • (E₁ t).comp (D₁ t))
    (hfac₂ : ∀ t, R'.num t = R'.denAt t • (E₂ t).comp (D₂ t)) :
    ∃ M : RationalFamily J₁ J₂ μ₁ μ₂, (∀ t, M.IsRegularAt t) ∧
      (∀ t, Function.Surjective (M.value t)) ∧
      ∀ t, (regularEval T 1 t * Y.denAt t) • (E₂ t).comp (M.num t) =
        (regularEval T 1 t * M.denAt t) • (Y.num t).comp (E₁ t) := by
  -- the identity where both reversals have nonzero denominators
  have hgen (t : ι → ℂ) (hR : R.denAt t ≠ 0) (hR' : R'.denAt t ≠ 0) (f : induced T Ba πa (θa t)) :
      Y.num t (E₁ t (D₁ t f)) = Y.denAt t • E₂ t (D₂ t f) := by
    have h := DFunLike.congr_fun (hcoc t) f
    simp only [Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply, hfac₁, hfac₂, map_smul] at h
    apply smul_right_injective _ (mul_ne_zero hR' hR)
    dsimp only
    generalize Y.num t (E₁ t (D₁ t f)) = P at h ⊢
    generalize E₂ t (D₂ t f) = Q at h ⊢
    linear_combination (norm := module) h
  -- a nonempty open set where both denominators are nonzero
  have hopen : IsOpen {t : ι → ℂ | R.denAt t ≠ 0 ∧ R'.denAt t ≠ 0} :=
    (isOpen_ne_fun (isEntire_continuous' (isEntire_regularEval T R.den)) continuous_const).inter
      (isOpen_ne_fun (isEntire_continuous' (isEntire_regularEval T R'.den)) continuous_const)
  have hne : {t : ι → ℂ | R.denAt t ≠ 0 ∧ R'.denAt t ≠ 0}.Nonempty := by
    obtain ⟨t', ht'⟩ := R'.den_ne_zero
    obtain ⟨t'', ht''⟩ := R.den_ne_zero
    by_contra hcon
    have hz : ∀ t ∈ {t : ι → ℂ | R'.denAt t ≠ 0}, R.denAt t = 0 := fun t ht => by
      by_contra h
      exact hcon ⟨t, h, ht⟩
    exact ht'' ((isEntire_regularEval T R.den).eq_zero_of_eqOn_open
      (isOpen_ne_fun (isEntire_continuous' (isEntire_regularEval T R'.den)) continuous_const)
      ⟨t', ht'⟩ (fun t ht => hz t ht) t'')
  -- the identity at every parameter
  have hall (t : ι → ℂ) (f : induced T Ba πa (θa t)) :
      Y.num t (E₁ t (D₁ t f)) = Y.denAt t • E₂ t (D₂ t f) := by
    apply compactRestriction_injective
    rw [Y.chart, he₁, hd₁, map_smul, he₂, hd₂]
    have hφ := compactRestriction_mem_chartRange f
    generalize compactRestriction f = φ at hφ ⊢
    let Ψ : (ι → ℂ) → CompactChart T B₂ π₂ := fun u =>
      Y.chartNumerator (parameterPoint T u) (e₁ (d₁ φ)) - Y.denAt u • e₂ (d₂ φ)
    have hΨ : IsEntireFamily Ψ :=
      (Y.isEntireFamily_chartNumerator (e₁ (d₁ φ))).sub
        ((IsEntireFamily.const (e₂ (d₂ φ))).smul (isEntire_regularEval T Y.den))
    have hz := hΨ.eq_zero_of_eqOn_open hopen hne (fun u hu => by
      obtain ⟨f', hf'⟩ := exists_compactRestriction_eq hφ (θa u)
      have h := congrArg compactRestriction (hgen u hu.1 hu.2 f')
      rw [Y.chart, he₁, hd₁, map_smul, he₂, hd₂, hf'] at h
      exact sub_eq_zero.mpr h) t
    exact sub_eq_zero.mp hz
  -- the kernel of `d₁` lies in that of `d₂` on compact restrictions
  have hkerφ (φ : CompactChart T Ba πa) (hφ : φ ∈ chartRange T Ba πa) (h : d₁ φ = 0) :
      d₂ φ = 0 := by
    obtain ⟨t₁, ht₁⟩ := Y.den_ne_zero
    obtain ⟨f, rfl⟩ := exists_compactRestriction_eq hφ (θa t₁)
    have hD : D₁ t₁ f = 0 := compactRestriction_injective _ (by rw [hd₁, h, map_zero])
    have hY := hall t₁ f
    rw [hD, map_zero, map_zero] at hY
    have hE : E₂ t₁ (D₂ t₁ f) = E₂ t₁ 0 := by
      rw [map_zero]
      exact (smul_eq_zero.mp hY.symm).resolve_left ht₁
    rw [← hd₂, hE₂ t₁ hE, map_zero]
  have hker (t : ι → ℂ) (f : induced T Ba πa (θa t)) (h : D₁ t f = 0) : D₂ t f = 0 := by
    apply compactRestriction_injective
    rw [hd₂, map_zero]
    refine hkerφ _ (compactRestriction_mem_chartRange f) ?_
    rw [← hd₁, h, map_zero]
  -- the constant chart map of the quotient
  let W := chartRange T Ba πa
  let d₁W := d₁.comp W.subtype
  let d₂W := d₂.comp W.subtype
  have hK : LinearMap.ker d₁W ≤ LinearMap.ker d₂W := fun x hx => hkerφ x.1 x.2 hx
  let m₀ : LinearMap.range d₁W →ₗ[ℂ] CompactChart T C₂ J₂ :=
    ((LinearMap.ker d₁W).liftQ d₂W hK).comp d₁W.quotKerEquivRange.symm.toLinearMap
  obtain ⟨m, hm⟩ := LinearMap.exists_extend m₀
  have hmφ (φ : CompactChart T Ba πa) (hφ : φ ∈ W) : m (d₁ φ) = d₂ φ := by
    have h := LinearMap.congr_fun hm ⟨d₁W ⟨φ, hφ⟩, LinearMap.mem_range_self _ _⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    change m (d₁W ⟨φ, hφ⟩) = d₂W ⟨φ, hφ⟩
    rw [h]
    change (LinearMap.ker d₁W).liftQ d₂W hK
      (d₁W.quotKerEquivRange.symm ⟨d₁W ⟨φ, hφ⟩, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  -- the maps `M t`
  choose M hM using fun t => exists_intertwining_factor (D₁ t) (D₂ t) (hD₁ t) (hker t)
  have hMchart (t : ι → ℂ) (g : induced T C₁ J₁ (μ₁ t)) :
      compactRestriction (M t g) = m (compactRestriction g) := by
    obtain ⟨f, rfl⟩ := hD₁ t g
    rw [hM, hd₂, hd₁, hmφ _ (compactRestriction_mem_chartRange f)]
  refine ⟨constantChartFamily M m hMchart, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · change (constantChartFamily M m hMchart).denAt t ≠ 0
    rw [constantChartFamily_denAt]
    exact one_ne_zero
  · rw [constantChartFamily_value]
    intro g₂
    obtain ⟨f, rfl⟩ := hD₂ t g₂
    exact ⟨D₁ t f, hM t f⟩
  · rw [constantChartFamily_denAt, regularEval_one, one_mul, one_mul, one_smul]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, rfl⟩ := hD₁ t g
    change Y.denAt t • E₂ t (M t (D₁ t f)) = Y.num t (E₁ t (D₁ t f))
    rw [hM, hall]

end Langlands.NormalizedIntertwining
