import Langlands.Representation.Plancherel.LeviInvariantIwasawaExchange

/-! # Exchanging two Iwasawa integrals of a Levi-covariant function

In a second countable topological group `G` with its Borel σ-algebra, let `M` normalize
`U` and `U'`, and let `K` be an open subgroup with `G = M U K = M U' K`. For `m ∈ M` and
`u ∈ U`, membership `m u ∈ K` is equivalent to `m ∈ K` and `u ∈ K`, and the same holds for
`U'`. The s-finite measures on `G`, `M`, `U` and `U'` are left invariant, with right invariance
on `M` and `U'`. The intersections of `M`, `U` and `U'` with `K` each have measure one.

Measurable maps `a : X₀ → G`, `b : X → G` and `c : X' → G` are given with s-finite coordinate
measures. The image measures under `(z, x) ↦ a(z) b(x)` and `(x, z) ↦ b(x) a(z)` agree with the
image of the measure on `U'` under inclusion in `G`. The image under `(z, y) ↦ a(z) c(y)` agrees
with the image of the measure on `U`. Assume conjugation by `m⁻¹` scales the measures on `U'`
and on the `b` coordinates by `χ(m)` and `cV(m)`, respectively, with `χ` measurable,
multiplicative and equal to one on `M ∩ K`.

The theorem `integral_exchange_covariant` takes a measurable function `Ψ : G → ℂ` invariant
under left translation by every `a(z)` and satisfying `Ψ(m x) = ρ(m) Ψ(x)` with `ρ cV = χ`.
If `(k, x) ↦ Ψ(b(x) k)` is jointly integrable for the restricted ambient measure on `K` times
the measure on `X`, then `∫_K ∫_X Ψ(b(x) k) dx dk = ∫_K ∫_{X'} Ψ(c(y) k) dy dk`.

The cutoff `φ(x) = ∫_M χ(m) ∫_X 1_K(m b(y) x) dy dm` gives an `M`-invariant product `Ψ φ.toReal`
and satisfies `∫⁻_{X₀} φ(a(z) x) dz = 1` for every `x`. The proof applies
`LeviInvariantIwasawaExchange.integral_exchange` to the product and integrates out the
`a` coordinates on both sides.
-/

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Measure

namespace Langlands.Plancherel.CovariantIwasawaExchange

open LeviInvariantIwasawaExchange

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ### Integrals against an image measure on a subgroup -/

section Pushforward

variable {W : Subgroup G} [MeasurableSpace W] [BorelSpace W] {μW : Measure W}
  {Y : Type*} [MeasurableSpace Y] {ξ : Measure Y} {e : Y → G}

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- If `μW` and `ξ` have the same image in `G`, they integrate `F ≥ 0` alike. -/
theorem lintegral_eq_of_map_eq (he : Measurable e) (hW : μW.map Subtype.val = ξ.map e)
    (F : G → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F w ∂μW = ∫⁻ y, F (e y) ∂ξ := by
  rw [← lintegral_map hF continuous_subtype_val.measurable, hW, lintegral_map hF he]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- If `μW` and `ξ` have the same image in `G`, integrability transfers. -/
theorem integrable_iff_of_map_eq (he : Measurable e) (hW : μW.map Subtype.val = ξ.map e)
    (F : G → ℂ) (hF : Measurable F) :
    Integrable (fun w : W => F w) μW ↔ Integrable (fun y => F (e y)) ξ := by
  have h1 := integrable_map_measure (μ := μW) (g := F) hF.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable
  have h2 := integrable_map_measure (μ := ξ) (g := F) hF.aestronglyMeasurable he.aemeasurable
  rw [hW] at h1
  exact h1.symm.trans h2

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- If `μW` and `ξ` have the same image in `G`, they integrate `F` alike. -/
theorem integral_eq_of_map_eq (he : Measurable e) (hW : μW.map Subtype.val = ξ.map e)
    (F : G → ℂ) (hF : Measurable F) :
    ∫ w, F w ∂μW = ∫ y, F (e y) ∂ξ := by
  have h1 := integral_map (μ := μW) (f := F) continuous_subtype_val.measurable.aemeasurable
    hF.aestronglyMeasurable
  have h2 := integral_map (μ := ξ) (f := F) he.aemeasurable hF.aestronglyMeasurable
  rw [hW] at h1
  exact h1.symm.trans h2

end Pushforward

/-! ### The cutoff -/

section Cutoff

variable {M U' : Subgroup G} (K : Subgroup G) [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace U'] [BorelSpace U']
  {X : Type*} [MeasurableSpace X] (ν : Measure X) (b : X → G)
  (μM : Measure M) (χ : M → ℝ≥0)

/-- The cutoff `φ(x) = ∫_M χ(m) ∫_X 1_K(m b(y) x) dν(y) dμM(m)`. -/
def covariantCutoff (x : G) : ℝ≥0∞ :=
  ∫⁻ m, (χ m : ℝ≥0∞) * ∫⁻ y, (K : Set G).indicator 1 ((m : G) * b y * x) ∂ν ∂μM

variable {K}

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem indicator_mul_mem {k : G} (hk : k ∈ K) (g : G) :
    (K : Set G).indicator (1 : G → ℝ≥0∞) (g * k) = (K : Set G).indicator 1 g := by
  by_cases hg : g ∈ K
  · rw [Set.indicator_of_mem (show g * k ∈ (K : Set G) from K.mul_mem hg hk),
      Set.indicator_of_mem (show g ∈ (K : Set G) from hg)]
    rfl
  · have hgk : g * k ∉ (K : Set G) := fun h => hg (by simpa using K.mul_mem h (K.inv_mem hk))
    rw [Set.indicator_of_notMem hgk, Set.indicator_of_notMem (show g ∉ (K : Set G) from hg)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
theorem measurable_indicator (hK : MeasurableSet (K : Set G)) :
    Measurable ((K : Set G).indicator (1 : G → ℝ≥0∞)) :=
  measurable_one.indicator hK

/-- `(x, m) ↦ χ(m) ∫_X 1_K(m b(y) x) dν(y)` is measurable. -/
theorem measurable_cutoffIntegrand [SFinite ν] (hK : MeasurableSet (K : Set G))
    (hb : Measurable b) (hχ : Measurable fun m => (χ m : ℝ≥0∞)) :
    Measurable fun q : G × M =>
      (χ q.2 : ℝ≥0∞) * ∫⁻ y, (K : Set G).indicator 1 ((q.2 : G) * b y * q.1) ∂ν := by
  have hval : Measurable (Subtype.val : M → G) := continuous_subtype_val.measurable
  have h : Measurable fun p : (G × M) × X =>
      (K : Set G).indicator (1 : G → ℝ≥0∞) ((p.1.2 : G) * b p.2 * p.1.1) :=
    (measurable_indicator hK).comp
      (((hval.comp (measurable_snd.comp measurable_fst)).mul (hb.comp measurable_snd)).mul
        (measurable_fst.comp measurable_fst))
  exact (hχ.comp measurable_snd).mul h.lintegral_prod_right'

theorem measurable_covariantCutoff [SFinite ν] [SFinite μM] (hK : MeasurableSet (K : Set G))
    (hb : Measurable b) (hχ : Measurable fun m => (χ m : ℝ≥0∞)) :
    Measurable (covariantCutoff K ν b μM χ) :=
  (measurable_cutoffIntegrand ν b χ hK hb hχ).lintegral_prod_right'

/-- **Covariance of the cutoff.** If conjugation by `m⁻¹` scales the coordinate measure `ν`
by `cV(m)` and `χ` is multiplicative, then `φ(m x) = cV(m) χ(m⁻¹) φ(x)`. -/
theorem covariantCutoff_mul [μM.IsMulRightInvariant]
    (hχmul : ∀ m m', χ (m * m') = χ m * χ m') (cV : M → ℝ≥0)
    (hcV : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ y, F ((m : G)⁻¹ * b y * m) ∂ν = cV m * ∫⁻ y, F (b y) ∂ν)
    (hK : MeasurableSet (K : Set G)) (m₀ : M) (x : G) :
    covariantCutoff K ν b μM χ ((m₀ : G) * x) =
      (cV m₀ : ℝ≥0∞) * (χ m₀⁻¹ : ℝ≥0∞) * covariantCutoff K ν b μM χ x := by
  set I : M → ℝ≥0∞ := fun m => ∫⁻ y, (K : Set G).indicator 1 ((m : G) * b y * x) ∂ν
    with hIdef
  have hI : ∀ m : M, ∫⁻ y, (K : Set G).indicator 1 ((m : G) * b y * ((m₀ : G) * x)) ∂ν =
      cV m₀ * I (m * m₀) := by
    intro m
    have hF : Measurable fun g : G =>
        (K : Set G).indicator (1 : G → ℝ≥0∞) ((m : G) * m₀ * g * x) :=
      (measurable_indicator hK).comp ((measurable_const.mul measurable_id).mul measurable_const)
    have h := hcV m₀ _ hF
    simp only [hIdef, Subgroup.coe_mul]
    rw [← h]
    refine lintegral_congr fun y => ?_
    congr 1
    group
  have hχcomp : ∀ m : M, χ (m * m₀⁻¹) * I m = χ m₀⁻¹ * (χ m * I m) := by
    intro m
    rw [hχmul, ENNReal.coe_mul]
    ring
  calc covariantCutoff K ν b μM χ ((m₀ : G) * x)
      = ∫⁻ m, (χ m : ℝ≥0∞) * (cV m₀ * I (m * m₀)) ∂μM := by
        refine lintegral_congr fun m => ?_
        rw [← hI m]
    _ = (cV m₀ : ℝ≥0∞) * ∫⁻ m, (χ m : ℝ≥0∞) * I (m * m₀) ∂μM := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine lintegral_congr fun m => ?_
        ring
    _ = (cV m₀ : ℝ≥0∞) * ∫⁻ m, (χ (m * m₀⁻¹) : ℝ≥0∞) * I m ∂μM := by
        congr 1
        rw [← lintegral_mul_right_eq_self (μ := μM)
          (fun m => (χ (m * m₀⁻¹) : ℝ≥0∞) * I m) m₀]
        simp only [mul_inv_cancel_right]
    _ = (cV m₀ : ℝ≥0∞) * ((χ m₀⁻¹ : ℝ≥0∞) * covariantCutoff K ν b μM χ x) := by
        congr 1
        simp only [hχcomp]
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        rfl
    _ = _ := by ring

variable {X₀ : Type*} [MeasurableSpace X₀] (ν₀ : Measure X₀) (a : X₀ → G) (μU' : Measure U')

/-- **Normalization of the cutoff.** If `(y, z) ↦ b(y) a(z)` carries `ν × ν₀` to the Haar
measure `μU'` of `U'`, `G = M U' K` with the splitting of `K`, the measures of `M ∩ K` and
`U' ∩ K` are one, `χ` is the scaling of `μU'` under conjugation and is trivial on `M ∩ K`,
then `∫_{X₀} φ(a(z) x) dν₀(z) = 1` for every `x`. -/
theorem lintegral_covariantCutoff [SFinite ν] [SFinite ν₀] [SFinite μM]
    [μM.IsMulRightInvariant] [μU'.IsMulRightInvariant]
    (hK : MeasurableSet (K : Set G)) (ha : Measurable a) (hb : Measurable b)
    (hχ : Measurable fun m => (χ m : ℝ≥0∞)) (hχmul : ∀ m m', χ (m * m') = χ m * χ m')
    (hχK : ∀ m : M, (m : G) ∈ K → χ m = 1)
    (hba : μU'.map Subtype.val = (ν.prod ν₀).map fun p => b p.1 * a p.2)
    (hfac : ∀ g : G, ∃ m : M, ∃ u : U', ∃ k ∈ K, g = (m : G) * u * k)
    (hsplit : ∀ (m : M) (u : U'), (m : G) * u ∈ K ↔ (m : G) ∈ K ∧ (u : G) ∈ K)
    (hU'K : μU' {u : U' | (u : G) ∈ K} = 1) (hMK : μM {m : M | (m : G) ∈ K} = 1)
    (hcU' : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ u, F ((m : G)⁻¹ * u * m) ∂μU' = χ m * ∫⁻ u, F u ∂μU')
    (x : G) : ∫⁻ z, covariantCutoff K ν b μM χ (a z * x) ∂ν₀ = 1 := by
  have hval : Measurable (Subtype.val : M → G) := continuous_subtype_val.measurable
  have hind := measurable_indicator (K := K) hK
  obtain ⟨m₁, u₁, k₁, hk₁, rfl⟩ := hfac x
  -- the inner double integral is an integral over `U'`
  have hA : ∀ m : M, ∫⁻ z, ∫⁻ y, (K : Set G).indicator 1
      ((m : G) * b y * (a z * ((m₁ : G) * u₁ * k₁))) ∂ν ∂ν₀ =
      ∫⁻ u : U', (K : Set G).indicator 1 ((m : G) * u * ((m₁ : G) * u₁ * k₁)) ∂μU' := by
    intro m
    have hF : Measurable fun g : G =>
        (K : Set G).indicator (1 : G → ℝ≥0∞) ((m : G) * g * ((m₁ : G) * u₁ * k₁)) :=
      hind.comp ((measurable_const.mul measurable_id).mul measurable_const)
    have hm : Measurable fun p : X × X₀ => b p.1 * a p.2 :=
      (hb.comp measurable_fst).mul (ha.comp measurable_snd)
    rw [lintegral_eq_of_map_eq hm hba _ hF,
      lintegral_prod_symm' (fun p : X × X₀ => (K : Set G).indicator (1 : G → ℝ≥0∞)
        ((m : G) * (b p.1 * a p.2) * ((m₁ : G) * u₁ * k₁))) (hF.comp hm)]
    refine lintegral_congr fun z => lintegral_congr fun y => ?_
    simp only [mul_assoc]
  -- evaluation of the integral over `U'`
  have hB : ∀ m : M, ∫⁻ u : U', (K : Set G).indicator 1
      ((m : G) * u * ((m₁ : G) * u₁ * k₁)) ∂μU' =
      χ m₁ * (K : Set G).indicator 1 ((m : G) * m₁) := by
    intro m
    have hF : Measurable fun g : G =>
        (K : Set G).indicator (1 : G → ℝ≥0∞) ((m : G) * m₁ * g * u₁) :=
      hind.comp ((measurable_const.mul measurable_id).mul measurable_const)
    have h := hcU' m₁ _ hF
    calc ∫⁻ u : U', (K : Set G).indicator 1 ((m : G) * u * ((m₁ : G) * u₁ * k₁)) ∂μU'
        = ∫⁻ u : U', (K : Set G).indicator 1
            ((m : G) * m₁ * ((m₁ : G)⁻¹ * u * m₁) * u₁) ∂μU' := by
          refine lintegral_congr fun u => ?_
          rw [show (m : G) * u * ((m₁ : G) * u₁ * k₁) =
            (m : G) * m₁ * ((m₁ : G)⁻¹ * u * m₁) * u₁ * k₁ by group, indicator_mul_mem hk₁]
      _ = χ m₁ * ∫⁻ u : U', (K : Set G).indicator 1 ((m : G) * m₁ * u * u₁) ∂μU' := h
      _ = χ m₁ * ∫⁻ u : U', (K : Set G).indicator 1 ((m : G) * m₁ * u) ∂μU' := by
          congr 1
          have := lintegral_mul_right_eq_self (μ := μU')
            (fun u : U' => (K : Set G).indicator (1 : G → ℝ≥0∞) ((m : G) * m₁ * u)) u₁
          simpa only [Subgroup.coe_mul, mul_assoc] using this
      _ = χ m₁ * (K : Set G).indicator 1 ((m : G) * m₁) := by
          congr 1
          have hsp : ∀ u : U', (K : Set G).indicator (1 : G → ℝ≥0∞) ((m : G) * m₁ * u) =
              (K : Set G).indicator 1 ((m : G) * m₁) *
                {u : U' | (u : G) ∈ K}.indicator 1 u := by
            intro u
            have h := hsplit (m * m₁) u
            simp only [Subgroup.coe_mul] at h
            by_cases hmK : (m : G) * m₁ ∈ K <;> by_cases huK : (u : G) ∈ K
            · rw [Set.indicator_of_mem (show _ ∈ (K : Set G) from h.mpr ⟨hmK, huK⟩),
                Set.indicator_of_mem (show (m : G) * m₁ ∈ (K : Set G) from hmK),
                Set.indicator_of_mem (show u ∈ {u : U' | (u : G) ∈ K} from huK)]
              simp
            · rw [Set.indicator_of_notMem (show _ ∉ (K : Set G) from fun h' => huK (h.mp h').2),
                Set.indicator_of_notMem (show u ∉ {u : U' | (u : G) ∈ K} from huK)]
              simp
            · rw [Set.indicator_of_notMem (show _ ∉ (K : Set G) from fun h' => hmK (h.mp h').1),
                Set.indicator_of_notMem (show (m : G) * m₁ ∉ (K : Set G) from hmK)]
              simp
            · rw [Set.indicator_of_notMem (show _ ∉ (K : Set G) from fun h' => hmK (h.mp h').1),
                Set.indicator_of_notMem (show (m : G) * m₁ ∉ (K : Set G) from hmK)]
              simp
          simp_rw [hsp]
          rw [lintegral_const_mul' _ _ (by
              by_cases hmK : (m : G) * m₁ ∈ (K : Set G)
              · rw [Set.indicator_of_mem hmK]; simp
              · rw [Set.indicator_of_notMem hmK]; simp),
            lintegral_indicator_one (s := {u : U' | (u : G) ∈ K})
              (continuous_subtype_val.measurable hK),
            hU'K, mul_one]
  have hmeas : Measurable fun q : X₀ × M =>
      (χ q.2 : ℝ≥0∞) * ∫⁻ y, (K : Set G).indicator 1
        ((q.2 : G) * b y * (a q.1 * ((m₁ : G) * u₁ * k₁))) ∂ν := by
    have h := measurable_cutoffIntegrand ν b χ hK hb hχ
    exact h.comp ((ha.comp measurable_fst).mul measurable_const |>.prodMk measurable_snd)
  have hχinv : ∀ m : M, χ (m * m₁⁻¹) * χ m₁ = χ m := by
    intro m
    rw [← hχmul, inv_mul_cancel_right]
  calc ∫⁻ z, covariantCutoff K ν b μM χ (a z * ((m₁ : G) * u₁ * k₁)) ∂ν₀
      = ∫⁻ m, ∫⁻ z, (χ m : ℝ≥0∞) * ∫⁻ y, (K : Set G).indicator 1
          ((m : G) * b y * (a z * ((m₁ : G) * u₁ * k₁))) ∂ν ∂ν₀ ∂μM :=
        lintegral_lintegral_swap (f := fun z m => (χ m : ℝ≥0∞) * ∫⁻ y, (K : Set G).indicator 1
          ((m : G) * b y * (a z * ((m₁ : G) * u₁ * k₁))) ∂ν) hmeas.aemeasurable
    _ = ∫⁻ m, (χ m : ℝ≥0∞) * ((χ m₁ : ℝ≥0∞) * (K : Set G).indicator 1 ((m : G) * m₁)) ∂μM := by
        refine lintegral_congr fun m => ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hA, hB]
    _ = ∫⁻ m, (χ (m * m₁⁻¹) : ℝ≥0∞) * ((χ m₁ : ℝ≥0∞) * (K : Set G).indicator 1 (m : G)) ∂μM := by
        rw [← lintegral_mul_right_eq_self (μ := μM)
          (fun m => (χ (m * m₁⁻¹) : ℝ≥0∞) * ((χ m₁ : ℝ≥0∞) * (K : Set G).indicator 1 (m : G))) m₁]
        simp only [mul_inv_cancel_right, Subgroup.coe_mul]
    _ = ∫⁻ m, {m : M | (m : G) ∈ K}.indicator 1 m ∂μM := by
        refine lintegral_congr fun m => ?_
        rw [← mul_assoc, ← ENNReal.coe_mul, hχinv]
        by_cases hm : (m : G) ∈ K
        · rw [Set.indicator_of_mem (show (m : G) ∈ (K : Set G) from hm),
            Set.indicator_of_mem (show m ∈ {m : M | (m : G) ∈ K} from hm), hχK m hm]
          simp
        · rw [Set.indicator_of_notMem (show (m : G) ∉ (K : Set G) from hm),
            Set.indicator_of_notMem (show m ∉ {m : M | (m : G) ∈ K} from hm)]
          simp
    _ = 1 := by
        rw [lintegral_indicator_one (s := {m : M | (m : G) ∈ K}) (hval hK), hMK]

end Cutoff

/-! ### The exchange -/

section Exchange

variable {M U U' K : Subgroup G} [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  [MeasurableSpace U'] [BorelSpace U'] [SecondCountableTopology U']
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
  {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
  {μU : Measure U} [SFinite μU] [μU.IsMulLeftInvariant]
  {μU' : Measure U'} [SFinite μU'] [μU'.IsMulLeftInvariant] [μU'.IsMulRightInvariant]
  {X₀ X X' : Type*} [MeasurableSpace X₀] [MeasurableSpace X] [MeasurableSpace X']
  {ν₀ : Measure X₀} {ν : Measure X} {ν' : Measure X'} [SFinite ν₀] [SFinite ν] [SFinite ν']
  {a : X₀ → G} {b : X → G} {c : X' → G}

omit [SecondCountableTopology G] [SFinite ν₀] in
/-- If `Ψ` is invariant under the points `a(z)` and `∫_{X₀} φ(a(z) y) dz = 1`, then
`∫_{X₀} Ψ(a(z) y) φ(a(z) y) dz = Ψ(y)`. -/
theorem integral_mul_cutoff (φ : G → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∀ y, ∫⁻ z, φ (a z * y) ∂ν₀ = 1) (ha : Measurable a)
    (Ψ : G → ℂ) (hΨa : ∀ z y, Ψ (a z * y) = Ψ y) (y : G) :
    ∫ z, Ψ (a z * y) * ((φ (a z * y)).toReal : ℂ) ∂ν₀ = Ψ y := by
  have hm : Measurable fun z => φ (a z * y) := hφ.comp (ha.mul_const y)
  simp_rw [hΨa]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_toReal (f := fun z => φ (a z * y)) hm.aemeasurable
      (ae_lt_top (f := fun z => φ (a z * y)) hm (by rw [hφ1 y]; exact ENNReal.one_ne_top)),
    hφ1 y]
  simp

/-- **Exchange of two Iwasawa integrals of a Levi-covariant function.** Let `M` normalize `U`
and `U'`, with `G = M U K = M U' K`, the splittings of `K` and the measures of `M ∩ K`, `U ∩ K`,
`U' ∩ K` equal to one. Let `(z, x) ↦ a(z) b(x)` and `(x, z) ↦ b(x) a(z)` carry `ν₀ × ν` and
`ν × ν₀` to the Haar measure `μU'` of `U'`, and `(z, y) ↦ a(z) c(y)` carry `ν₀ × ν'` to the Haar
measure `μU` of `U`. Let conjugation by `m⁻¹` scale `μU'` by the multiplicative `χ(m)`, trivial
on `M ∩ K`, and the coordinate measure `ν` by `cV(m)`. Let `Ψ` be measurable, invariant under left
translation by the points `a(z)`, with `Ψ(m x) = ρ(m) Ψ(x)` and `ρ cV = χ`, and let
`(k, x) ↦ Ψ(b(x) k)` be integrable on `K × X`. Then
`∫_K ∫_X Ψ(b(x) k) dx dk = ∫_K ∫_{X'} Ψ(c(y) k) dy dk`. -/
theorem integral_exchange_covariant (hK : IsOpen (K : Set G))
    (hMU : M ≤ Subgroup.normalizer (U : Set G))
    (hfacU : ∀ g : G, ∃ m : M, ∃ u : U, ∃ k ∈ K, g = (m : G) * u * k)
    (hsplitU : ∀ (m : M) (u : U), (m : G) * u ∈ K ↔ (m : G) ∈ K ∧ (u : G) ∈ K)
    (hUK : μU {u : U | (u : G) ∈ K} = 1)
    (hMU' : M ≤ Subgroup.normalizer (U' : Set G))
    (hfacU' : ∀ g : G, ∃ m : M, ∃ u : U', ∃ k ∈ K, g = (m : G) * u * k)
    (hsplitU' : ∀ (m : M) (u : U'), (m : G) * u ∈ K ↔ (m : G) ∈ K ∧ (u : G) ∈ K)
    (hU'K : μU' {u : U' | (u : G) ∈ K} = 1)
    (hMK : μM {m : M | (m : G) ∈ K} = 1)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hab : μU'.map Subtype.val = (ν₀.prod ν).map fun p => a p.1 * b p.2)
    (hba : μU'.map Subtype.val = (ν.prod ν₀).map fun p => b p.1 * a p.2)
    (hac : μU.map Subtype.val = (ν₀.prod ν').map fun p => a p.1 * c p.2)
    (χ cV ρ : M → ℝ≥0) (hχ : Measurable fun m => (χ m : ℝ≥0∞))
    (hχmul : ∀ m m', χ (m * m') = χ m * χ m') (hχK : ∀ m : M, (m : G) ∈ K → χ m = 1)
    (hcU' : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ u, F ((m : G)⁻¹ * u * m) ∂μU' = χ m * ∫⁻ u, F u ∂μU')
    (hcV : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ y, F ((m : G)⁻¹ * b y * m) ∂ν = cV m * ∫⁻ y, F (b y) ∂ν)
    (hρ : ∀ m, ρ m * cV m = χ m)
    (Ψ : G → ℂ) (hΨ : Measurable Ψ)
    (hΨM : ∀ (m : M) (x : G), Ψ ((m : G) * x) = ((ρ m : ℝ) : ℂ) * Ψ x)
    (hΨa : ∀ z x, Ψ (a z * x) = Ψ x)
    (hint : Integrable (fun p : G × X => Ψ (b p.2 * p.1)) ((μ.restrict (K : Set G)).prod ν)) :
    ∫ k in (K : Set G), ∫ x, Ψ (b x * k) ∂ν ∂μ =
      ∫ k in (K : Set G), ∫ y, Ψ (c y * k) ∂ν' ∂μ := by
  have hKm : MeasurableSet (K : Set G) := hK.measurableSet
  set φ := covariantCutoff K ν b μM χ with hφdef
  have hφ : Measurable φ := measurable_covariantCutoff ν b μM χ hKm hb hχ
  have hφ1 : ∀ y, ∫⁻ z, φ (a z * y) ∂ν₀ = 1 := fun y =>
    lintegral_covariantCutoff ν b μM χ ν₀ a μU' hKm ha hb hχ hχmul hχK hba hfacU' hsplitU'
      hU'K hMK hcU' y
  have hφM : ∀ (m : M) x, φ ((m : G) * x) = (cV m : ℝ≥0∞) * (χ m⁻¹ : ℝ≥0∞) * φ x :=
    fun m x => covariantCutoff_mul ν b μM χ hχmul cV hcV hKm m x
  set Θ : G → ℂ := fun x => Ψ x * ((φ x).toReal : ℂ) with hΘdef
  have hΘ : Measurable Θ := hΨ.mul (Complex.measurable_ofReal.comp hφ.ennreal_toReal)
  have hχ1 : χ 1 = 1 := hχK 1 K.one_mem
  -- `Θ = Ψ φ` is invariant under left translation by `M`
  have hinv : ∀ (m : M) (g : G), Θ ((m : G) * g) = Θ g := by
    intro m g
    have hkey : ρ m * cV m * χ m⁻¹ = 1 := by rw [hρ, ← hχmul, mul_inv_cancel, hχ1]
    have hkeyC : ((ρ m : ℝ) : ℂ) * ((cV m : ℝ) : ℂ) * ((χ m⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast hkey
    simp only [hΘdef, hΨM, hφM, ENNReal.toReal_mul, ENNReal.coe_toReal]
    push_cast
    linear_combination (Ψ g * ((φ g).toReal : ℂ)) * hkeyC
  have henorm : ∀ t : ℝ≥0∞, ‖((t.toReal : ℝ) : ℂ)‖ₑ ≤ t := by
    intro t
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have habm : Measurable fun p : X₀ × X => a p.1 * b p.2 :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have hacm : Measurable fun p : X₀ × X' => a p.1 * c p.2 :=
    (ha.comp measurable_fst).mul (hc.comp measurable_snd)
  -- the norm integral over `U'` is bounded by that of `Ψ` over the coordinates of `b`
  have hbound : ∀ k : G,
      ∫⁻ u : U', ‖Θ ((u : G) * k)‖ₑ ∂μU' ≤ ∫⁻ x, ‖Ψ (b x * k)‖ₑ ∂ν := by
    intro k
    have hF : Measurable fun g : G => ‖Ψ (g * k)‖ₑ * φ (g * k) :=
      ((hΨ.comp (measurable_id.mul_const k)).enorm).mul (hφ.comp (measurable_id.mul_const k))
    calc ∫⁻ u : U', ‖Θ ((u : G) * k)‖ₑ ∂μU'
        ≤ ∫⁻ u : U', ‖Ψ ((u : G) * k)‖ₑ * φ ((u : G) * k) ∂μU' := by
          refine lintegral_mono fun u => ?_
          simp only [hΘdef, enorm_mul]
          gcongr
          exact henorm _
      _ = ∫⁻ p : X₀ × X, ‖Ψ (a p.1 * b p.2 * k)‖ₑ * φ (a p.1 * b p.2 * k) ∂(ν₀.prod ν) :=
          lintegral_eq_of_map_eq habm hab _ hF
      _ = ∫⁻ x, ∫⁻ z, ‖Ψ (a z * b x * k)‖ₑ * φ (a z * b x * k) ∂ν₀ ∂ν :=
          lintegral_prod_symm' (fun p : X₀ × X => ‖Ψ (a p.1 * b p.2 * k)‖ₑ *
            φ (a p.1 * b p.2 * k)) (hF.comp habm)
      _ = ∫⁻ x, ‖Ψ (b x * k)‖ₑ ∂ν := by
          refine lintegral_congr fun x => ?_
          simp only [mul_assoc, hΨa]
          rw [lintegral_const_mul' _ _ enorm_ne_top, hφ1, mul_one]
  -- joint integrability over `K × U'`
  have hΘU'm : Measurable fun p : G × U' => Θ ((p.2 : G) * p.1) :=
    hΘ.comp ((continuous_subtype_val.measurable.comp measurable_snd).mul measurable_fst)
  have hΨbm : Measurable fun p : G × X => Ψ (b p.2 * p.1) :=
    hΨ.comp ((hb.comp measurable_snd).mul measurable_fst)
  have hintU' : Integrable (fun p : G × U' => Θ ((p.2 : G) * p.1))
      ((μ.restrict (K : Set G)).prod μU') := by
    refine ⟨hΘU'm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖Θ ((p.2 : G) * p.1)‖ₑ ∂((μ.restrict (K : Set G)).prod μU') < ∞
    calc ∫⁻ p, ‖Θ ((p.2 : G) * p.1)‖ₑ ∂((μ.restrict (K : Set G)).prod μU')
        = ∫⁻ k, ∫⁻ u : U', ‖Θ ((u : G) * k)‖ₑ ∂μU' ∂(μ.restrict (K : Set G)) :=
          lintegral_prod _ hΘU'm.enorm.aemeasurable
      _ ≤ ∫⁻ k, ∫⁻ x, ‖Ψ (b x * k)‖ₑ ∂ν ∂(μ.restrict (K : Set G)) :=
          lintegral_mono fun k => hbound k
      _ = ∫⁻ p, ‖Ψ (b p.2 * p.1)‖ₑ ∂((μ.restrict (K : Set G)).prod ν) :=
          (lintegral_prod _ hΨbm.enorm.aemeasurable).symm
      _ < ∞ := hint.2
  -- the exchange for the `M`-invariant function `Θ`
  obtain ⟨hintU, hex⟩ := integral_exchange (μ := μ) (μM := μM) (μU := μU) (μV := μU') hK hMU
    hfacU hsplitU hUK hMU' hfacU' hsplitU' hU'K hMK Θ hΘ hinv hintU'
  -- the integral of `Θ` over `U'` is the integral of `Ψ` over the coordinates of `b`
  have hD : ∀ᵐ k ∂(μ.restrict (K : Set G)),
      ∫ u : U', Θ ((u : G) * k) ∂μU' = ∫ x, Ψ (b x * k) ∂ν := by
    filter_upwards [hintU'.prod_right_ae] with k hk
    have hFk : Measurable fun g : G => Θ (g * k) := hΘ.comp (measurable_id.mul_const k)
    have hk' : Integrable (fun p : X₀ × X => Θ (a p.1 * b p.2 * k)) (ν₀.prod ν) :=
      (integrable_iff_of_map_eq habm hab _ hFk).mp hk
    rw [integral_eq_of_map_eq habm hab _ hFk]
    rw [integral_prod_symm (fun p : X₀ × X => Θ (a p.1 * b p.2 * k)) hk']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΘdef, mul_assoc]
    exact integral_mul_cutoff φ hφ hφ1 ha Ψ hΨa (b x * k)
  -- the integral of `Θ` over `U` is the integral of `Ψ` over the coordinates of `c`
  have hD' : ∀ᵐ k ∂(μ.restrict (K : Set G)),
      ∫ u : U, Θ ((u : G) * k) ∂μU = ∫ y, Ψ (c y * k) ∂ν' := by
    filter_upwards [hintU.prod_right_ae] with k hk
    have hFk : Measurable fun g : G => Θ (g * k) := hΘ.comp (measurable_id.mul_const k)
    have hk' : Integrable (fun p : X₀ × X' => Θ (a p.1 * c p.2 * k)) (ν₀.prod ν') :=
      (integrable_iff_of_map_eq hacm hac _ hFk).mp hk
    rw [integral_eq_of_map_eq hacm hac _ hFk]
    rw [integral_prod_symm (fun p : X₀ × X' => Θ (a p.1 * c p.2 * k)) hk']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hΘdef, mul_assoc]
    exact integral_mul_cutoff φ hφ hφ1 ha Ψ hΨa (c y * k)
  calc ∫ k in (K : Set G), ∫ x, Ψ (b x * k) ∂ν ∂μ
      = ∫ k in (K : Set G), ∫ u : U', Θ ((u : G) * k) ∂μU' ∂μ :=
        integral_congr_ae (hD.mono fun k hk => hk.symm)
    _ = ∫ k in (K : Set G), ∫ u : U, Θ ((u : G) * k) ∂μU ∂μ := hex
    _ = ∫ k in (K : Set G), ∫ y, Ψ (c y * k) ∂ν' ∂μ := integral_congr_ae hD'

end Exchange

/-! ### Integrability over `K` times a coordinate space -/

section Integrability

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {b : X → G}
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {K K' : Subgroup G}

/-- If `Ψ` is invariant under right translation by an open subgroup and `x ↦ Ψ(b(x) k)` is
integrable for every `k ∈ K`, with `K` compact open, then `(k, x) ↦ Ψ(b(x) k)` is integrable on
`K × X`. This is `LeviInvariantIwasawaExchange.integrable_iwasawaCoordinates` with a coordinate
map `b` in place of the inclusion of a subgroup. -/
theorem integrable_coordinates (hb : Measurable b) (hK' : IsOpen (K' : Set G))
    (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (Ψ : G → ℂ) (hright : ∀ g : G, ∀ k ∈ K', Ψ (g * k) = Ψ g)
    (hint : ∀ k ∈ K, Integrable (fun x => Ψ (b x * k)) ν) :
    Integrable (fun p : G × X => Ψ (b p.2 * p.1)) ((μ.restrict (K : Set G)).prod ν) := by
  have hc := continuous_of_mul_right_invariant hK' Ψ hright
  have hmeas : AEStronglyMeasurable (fun p : G × X => Ψ (b p.2 * p.1))
      ((μ.restrict (K : Set G)).prod ν) :=
    (hc.measurable.comp ((hb.comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_restrict_of_forall_mem hK.measurableSet fun k hk => hint k hk, ?_⟩
  have hcont : Continuous fun k : G => ∫ x, ‖Ψ (b x * k)‖ ∂ν := by
    refine continuous_of_mul_right_invariant hK' _ fun g k hk => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← mul_assoc, hright _ k hk]
  exact hcont.continuousOn.integrableOn_compact' hKc hK.measurableSet

end Integrability

end Langlands.Plancherel.CovariantIwasawaExchange
