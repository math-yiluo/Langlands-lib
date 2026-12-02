import Langlands.BaseChange.GeneralLinearCompactConjugationAverage
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.WeylTorusOrbitalSection
import Langlands.Group.GL.CartanProof
import Langlands.Group.GL.UpperTriangularCartan
import Langlands.Representation.CuspidalSupport.LeviGapVanishing

/-!
# Conjugation integrals of a spherical function on `GL_n(F)`
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.BaseChange

section SphericalAverage

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

omit [SFinite μ] in
/-- Two-sided translation `z ↦ k z k'` preserves set integrals over a set invariant under it. -/
theorem setLIntegral_mul_mul_eq {Ω : Set G} (hΩm : MeasurableSet Ω) {k k' : G}
    (hΩ : ∀ z, k * z * k' ∈ Ω ↔ z ∈ Ω) (g : G → ℝ≥0∞) :
    ∫⁻ z in Ω, g (k * z * k') ∂μ = ∫⁻ z in Ω, g z ∂μ := by
  rw [← lintegral_indicator hΩm, ← lintegral_indicator hΩm]
  have h1 : (fun z => Ω.indicator (fun z => g (k * z * k')) z) =
      fun z => Ω.indicator g (k * z * k') := by
    funext z
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hΩ z).mpr hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hΩ z).mp h)]
  rw [h1]
  calc ∫⁻ z, Ω.indicator g (k * z * k') ∂μ
      = ∫⁻ z, (fun x => Ω.indicator g (k * x)) (z * k') ∂μ := by simp only [mul_assoc]
    _ = ∫⁻ z, Ω.indicator g (k * z) ∂μ :=
      lintegral_mul_right_eq_self (μ := μ) (fun x => Ω.indicator g (k * x)) k'
    _ = ∫⁻ z, Ω.indicator g z ∂μ := lintegral_mul_left_eq_self _ k

/-- **Averaging a spherical function over a bi-invariant set.** Let `ξ` satisfy the functional
equation `∫_K ξ(x k y) dk = μ(K) ξ(x) ξ(y)` of a spherical function, and let `Ω` be invariant
under `z ↦ k z k'` for `k, k' ∈ K`. Then `∫_Ω ξ(a z b) dz = ξ(a) ξ(b) ∫_Ω ξ(z) dz`. -/
theorem setLIntegral_mul_mul_eq_of_functionalEquation {K Ω : Set G} (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hΩm : MeasurableSet Ω)
    (hΩ : ∀ k ∈ K, ∀ k' ∈ K, ∀ z, k * z * k' ∈ Ω ↔ z ∈ Ω)
    {ξ : G → ℝ≥0∞} (hξ : Measurable ξ)
    (hfe : ∀ x y, ∫⁻ k in K, ξ (x * k * y) ∂μ = μ K * (ξ x * ξ y)) (a b : G) :
    ∫⁻ z in Ω, ξ (a * z * b) ∂μ = ξ a * ξ b * ∫⁻ z in Ω, ξ z ∂μ := by
  set I := ∫⁻ z in Ω, ξ (a * z * b) ∂μ
  let f : G → G → G → ℝ≥0∞ := fun k k' z => ξ (a * (k * z * k') * b)
  have hf (k : G) : Measurable (Function.uncurry (f k)) :=
    hξ.comp ((measurable_const.mul ((measurable_const.mul measurable_snd).mul
      measurable_fst)).mul measurable_const)
  -- the double average of the translated integrals equals `μ(K)² I`
  have hA : ∫⁻ k in K, ∫⁻ k' in K, ∫⁻ z in Ω, f k k' z ∂μ ∂μ ∂μ = μ K * (μ K * I) := by
    have hin : ∀ k ∈ K, ∫⁻ k' in K, ∫⁻ z in Ω, f k k' z ∂μ ∂μ = μ K * I := by
      intro k hk
      rw [setLIntegral_congr_fun hKm fun k' hk' =>
        setLIntegral_mul_mul_eq (μ := μ) hΩm (hΩ k hk k' hk') fun z => ξ (a * z * b)]
      rw [setLIntegral_const, mul_comm]
    rw [setLIntegral_congr_fun hKm hin, setLIntegral_const, mul_comm]
  -- computing the same average with the functional equation
  have hB : ∫⁻ k in K, ∫⁻ k' in K, ∫⁻ z in Ω, f k k' z ∂μ ∂μ ∂μ =
      μ K * (μ K * (ξ a * ξ b * ∫⁻ z in Ω, ξ z ∂μ)) := by
    have hswap (k : G) : ∫⁻ k' in K, ∫⁻ z in Ω, f k k' z ∂μ ∂μ =
        ∫⁻ z in Ω, μ K * (ξ (a * k * z) * ξ b) ∂μ := by
      rw [lintegral_lintegral_swap (hf k).aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [← hfe]
      refine lintegral_congr fun k' => ?_
      simp only [f, mul_assoc]
    simp_rw [hswap]
    have hg : Measurable (Function.uncurry fun (k z : G) => μ K * (ξ (a * k * z) * ξ b)) :=
      measurable_const.mul ((hξ.comp ((measurable_const.mul measurable_fst).mul
        measurable_snd)).mul measurable_const)
    rw [lintegral_lintegral_swap hg.aemeasurable]
    have hz : ∀ z, ∫⁻ k in K, μ K * (ξ (a * k * z) * ξ b) ∂μ =
        μ K * (μ K * (ξ a * ξ z) * ξ b) := by
      intro z
      have hm : Measurable fun k => ξ (a * k * z) := hξ.comp (by fun_prop)
      rw [lintegral_const_mul _ (hm.mul_const _), lintegral_mul_const _ hm, hfe]
    simp_rw [hz]
    have hconst : (fun z => μ K * (μ K * (ξ a * ξ z) * ξ b)) =
        fun z => μ K * (μ K * (ξ a * ξ b)) * ξ z := by
      funext z
      ring
    rw [hconst, lintegral_const_mul _ hξ]
    ring
  have h2 : μ K * μ K ≠ 0 := mul_ne_zero hK0 hK0
  have h2' : μ K * μ K ≠ ⊤ := ENNReal.mul_ne_top hKtop hKtop
  apply (ENNReal.mul_right_inj h2 h2').mp
  rw [mul_assoc, ← hA, hB]
  ring

end SphericalAverage

section ConjugationIntegral

open GeneralLinear GeneralLinear.Iwasawa

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integralRange_eq_rankPrincipalLevel_zero (n : ℕ) :
    integralRange (ValuativeRel.valuation F) n = rankPrincipalLevel F n 0 := by
  cases n with
  | zero =>
    ext g
    rw [eq_one_of_rank_zero F g]
    simp
  | succ n =>
    rw [rankPrincipalLevel_succ, Conductor.principalLevelSubgroup_zero, integralRange_succ]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by a dominant diagonal matrix keeps integral upper triangular matrices
integral. -/
theorem torus_mul_mul_inv_mem_integralRange {ϖ : Fˣ}
    (hϖ : ValuativeRel.valuation F (ϖ : F) ≤ 1) {lam : Fin n → ℤ} (hlam : Antitone lam)
    {p : GeneralLinear n F} (hp : p ∈ upperTriangularSubgroup n F)
    (hpK : p ∈ integralRange (ValuativeRel.valuation F) n) :
    torus ϖ lam * p * (torus ϖ lam)⁻¹ ∈ integralRange (ValuativeRel.valuation F) n := by
  rw [integralRange_eq_rankPrincipalLevel_zero] at hpK ⊢
  exact torus_conj_mem_rankPrincipalLevel_of_upperTriangular hϖ hlam hp hpK

/-- **Conjugation integrals of a spherical function.** Let `ξ ≥ 0` be a continuous function on
`GL_n(F)` that is bi-invariant under `K₀ = GL_n(𝒪)`, satisfies `ξ(g⁻¹) = ξ(g)` and the
functional equation `∫_{K₀} ξ(x k y) dk = μ(K₀) ξ(x) ξ(y)`, and whose square is integrable
against `(1 + σ)^(-d)`. For a compact set `S` of a rational maximal torus there is `C ≥ 0` with
`∫ ξ(y⁻¹ t y) (1 + σ(y))^(-d) dy ≤ C / √|D(t)|` for every `t ∈ S` with `D(t) ≠ 0`. -/
theorem WeylTorus.exists_conjugation_lintegral_le (hn : 0 < n) (T : WeylTorus F n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    (S : Set T.val) (hS : IsCompact S)
    (ξ : GeneralLinear n F → ℝ) (hξc : Continuous ξ) (hξ0 : ∀ g, 0 ≤ ξ g)
    (hξK : ∀ k ∈ integralRange (ValuativeRel.valuation F) n,
      ∀ k' ∈ integralRange (ValuativeRel.valuation F) n, ∀ g, ξ (k * g * k') = ξ g)
    (hξinv : ∀ g, ξ g⁻¹ = ξ g)
    (hfe : ∀ x y, ∫⁻ k in (integralRange (ValuativeRel.valuation F) n :
        Set (GeneralLinear n F)), ENNReal.ofReal (ξ (x * k * y)) ∂μG =
      μG (integralRange (ValuativeRel.valuation F) n) * ENNReal.ofReal (ξ x * ξ y))
    (d : ℝ) (hd0 : 0 ≤ d)
    (hd : ∫⁻ g, ENNReal.ofReal (ξ g ^ 2 * (1 + matrixHeight F n g) ^ (-d)) ∂μG < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, weylDiscriminant (t : GeneralLinear n F) ≠ 0 →
      ∫⁻ y, ENNReal.ofReal (ξ (y⁻¹ * t * y) * (1 + matrixHeight F n y) ^ (-d)) ∂μG ≤
        ENNReal.ofReal (C / Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (weylDiscriminant (t : GeneralLinear n F)))) := by
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μG
  set K₀ : Subgroup (GeneralLinear n F) := integralRange (ValuativeRel.valuation F) n
    with hK₀def
  have hK₀c : IsCompact (K₀ : Set (GeneralLinear n F)) :=
    CuspidalSupport.LeviAdmissibility.isCompact_integralRange n
  have hK₀o : IsOpen (K₀ : Set (GeneralLinear n F)) :=
    CuspidalSupport.LeviAdmissibility.isOpen_integralRange n
  have hK₀m : MeasurableSet (K₀ : Set (GeneralLinear n F)) := hK₀o.measurableSet
  have hK₀0 : μG K₀ ≠ 0 := (hK₀o.measure_pos μG ⟨1, K₀.one_mem⟩).ne'
  have hK₀top : μG K₀ ≠ ⊤ := hK₀c.measure_lt_top.ne
  have hσc := continuous_matrixHeight_of_pos (F := F) hn
  have hpos : ∀ y : GeneralLinear n F, 0 < 1 + matrixHeight F n y := fun y => by
    have := matrixHeight_nonneg (F := F) y
    positivity
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizingElement F
  -- the compact open set of integral upper triangular matrices
  let U : Set (upperTriangularSubgroup n F) := {p | (p : GeneralLinear n F) ∈ K₀}
  have hUo : IsOpen U := hK₀o.preimage continuous_subtype_val
  have hUc : IsCompact U :=
    (isClosed_upperTriangularSubgroup n F).isClosedEmbedding_subtypeVal.isCompact_preimage hK₀c
  have hUn : U.Nonempty := ⟨1, K₀.one_mem⟩
  obtain ⟨Ω, C, hΩc, hC0, havg⟩ :=
    generalLinearCompactConjugationAverage F n T μG S U K₀ hS hUc hUo hUn hK₀c
  -- the bi-invariant hull `K₀ Ω K₀`
  let mul3 : GeneralLinear n F × GeneralLinear n F × GeneralLinear n F → GeneralLinear n F :=
    fun x => x.1 * x.2.1 * x.2.2
  let Ω' : Set (GeneralLinear n F) := mul3 '' ((K₀ : Set _) ×ˢ Ω ×ˢ (K₀ : Set _))
  have hΩ'c : IsCompact Ω' :=
    (hK₀c.prod (hΩc.prod hK₀c)).image (by fun_prop)
  have hΩ'm : MeasurableSet Ω' := hΩ'c.isClosed.measurableSet
  have hΩΩ' : Ω ⊆ Ω' := fun z hz =>
    ⟨(1, z, 1), ⟨K₀.one_mem, hz, K₀.one_mem⟩, by simp [mul3]⟩
  have hΩ'inv : ∀ k ∈ K₀, ∀ k' ∈ K₀, ∀ z, k * z * k' ∈ Ω' ↔ z ∈ Ω' := by
    intro k hk k' hk' z
    constructor
    · rintro ⟨⟨a, w, b⟩, ⟨ha, hw, hb⟩, hz⟩
      refine ⟨(k⁻¹ * a, w, b * k'⁻¹), ⟨K₀.mul_mem (K₀.inv_mem hk) ha, hw,
        K₀.mul_mem hb (K₀.inv_mem hk')⟩, ?_⟩
      have hz' : a * w * b = k * z * k' := hz
      change k⁻¹ * a * w * (b * k'⁻¹) = z
      calc k⁻¹ * a * w * (b * k'⁻¹) = k⁻¹ * (a * w * b) * k'⁻¹ := by group
        _ = z := by rw [hz']; group
    · rintro ⟨⟨a, w, b⟩, ⟨ha, hw, hb⟩, hz⟩
      refine ⟨(k * a, w, b * k'), ⟨K₀.mul_mem hk ha, hw, K₀.mul_mem hb hk'⟩, ?_⟩
      have hz' : a * w * b = z := hz
      change k * a * w * (b * k') = k * z * k'
      rw [← hz']
      group
  set M : ℝ≥0∞ := ∫⁻ z in Ω', ENNReal.ofReal (ξ z) ∂μG with hMdef
  have hMtop : M ≠ ⊤ :=
    (setLIntegral_lt_top_of_isCompact hΩ'c.measure_lt_top.ne hΩ'c
      (f := fun z => Real.toNNReal (ξ z)) (continuous_real_toNNReal.comp hξc)).ne
  -- the functional equation in `ℝ≥0∞`
  have hfe' : ∀ x y, ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ENNReal.ofReal (ξ (x * k * y)) ∂μG =
      μG K₀ * (ENNReal.ofReal (ξ x) * ENNReal.ofReal (ξ y)) := fun x y => by
    rw [hfe, ENNReal.ofReal_mul (hξ0 x)]
  have hξm : Measurable fun z => ENNReal.ofReal (ξ z) := hξc.measurable.ennreal_ofReal
  -- the inner conjugation average for a fixed `y`
  have hinner : ∀ t ∈ S, weylDiscriminant (t : GeneralLinear n F) ≠ 0 →
      ∀ y : GeneralLinear n F,
      ∫⁻ k in (K₀ : Set (GeneralLinear n F)),
          ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * t * k) * y)) ∂μG ≤
        ENNReal.ofReal (C / Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (weylDiscriminant (t : GeneralLinear n F)))) *
          (ENNReal.ofReal (ξ y) * ENNReal.ofReal (ξ y) * M) := by
    intro t ht hD y
    obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, hy⟩ := Cartan.exists_cartan hϖ n y⁻¹
    set a := torus ϖ lam with hadef
    have hy' : y = k₂⁻¹ * a⁻¹ * k₁⁻¹ := by
      rw [← inv_inv y, hy]
      group
    let φ : GeneralLinear n F → ℝ≥0∞ := fun z => ENNReal.ofReal (ξ (a * z * a⁻¹))
    have hφm : Measurable φ :=
      (hξc.comp ((continuous_const.mul continuous_id).mul continuous_const)).measurable.ennreal_ofReal
    have hφU : ∀ p ∈ U, ∀ z, φ ((p : GeneralLinear n F) * z) = φ z := by
      intro p hp z
      have hmem : a * (p : GeneralLinear n F) * a⁻¹ ∈ K₀ :=
        torus_mul_mul_inv_mem_integralRange hϖ.1.le hlam p.property hp
      change ENNReal.ofReal (ξ (a * ((p : GeneralLinear n F) * z) * a⁻¹)) =
        ENNReal.ofReal (ξ (a * z * a⁻¹))
      have he : a * ((p : GeneralLinear n F) * z) * a⁻¹ =
          (a * (p : GeneralLinear n F) * a⁻¹) * (a * z * a⁻¹) * 1 := by group
      rw [he, hξK _ hmem _ K₀.one_mem]
    -- rewrite the integrand through the Cartan decomposition
    have h1 : ∀ k : GeneralLinear n F, ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * t * k) * y)) =
        φ ((1 * k * k₂⁻¹)⁻¹ * t * (1 * k * k₂⁻¹)) := by
      intro k
      have he : y⁻¹ * (k⁻¹ * t * k) * y =
          k₁ * (a * ((1 * k * k₂⁻¹)⁻¹ * t * (1 * k * k₂⁻¹)) * a⁻¹) * k₁⁻¹ := by
        rw [hy']
        group
      change _ = ENNReal.ofReal (ξ (a * ((1 * k * k₂⁻¹)⁻¹ * t * (1 * k * k₂⁻¹)) * a⁻¹))
      rw [he, hξK _ hk₁ _ (K₀.inv_mem hk₁)]
    have h2 : ∫⁻ k in (K₀ : Set (GeneralLinear n F)),
        ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * t * k) * y)) ∂μG =
        ∫⁻ k in (K₀ : Set (GeneralLinear n F)), φ (k⁻¹ * t * k) ∂μG := by
      simp_rw [h1]
      exact setLIntegral_mul_mul_eq (μ := μG) hK₀m (k := 1) (k' := k₂⁻¹)
        (fun z => by
          rw [one_mul]
          exact ⟨fun h => by simpa using K₀.mul_mem h hk₂,
            fun h => K₀.mul_mem h (K₀.inv_mem hk₂)⟩)
        (fun z => φ (z⁻¹ * t * z))
    have h3 := havg t ht hD φ hφm hφU
    have h4 : ∫⁻ z in Ω, φ z ∂μG ≤ ENNReal.ofReal (ξ a) * ENNReal.ofReal (ξ a⁻¹) * M :=
      (lintegral_mono_set hΩΩ').trans_eq
        (setLIntegral_mul_mul_eq_of_functionalEquation (μ := μG) hK₀m hK₀0 hK₀top hΩ'm
          hΩ'inv hξm hfe' a a⁻¹)
    have ha : ξ a = ξ y := by
      have he : a = k₁⁻¹ * y⁻¹ * k₂⁻¹ := by rw [hy]; group
      rw [he, hξK _ (K₀.inv_mem hk₁) _ (K₀.inv_mem hk₂), hξinv]
    have ha' : ξ a⁻¹ = ξ y := by rw [hξinv, ha]
    rw [h2]
    refine h3.trans (mul_le_mul_right ?_ _)
    rw [ha, ha'] at h4
    exact h4
  -- the height on `K₀` is bounded
  obtain ⟨B0, hB0⟩ := (hK₀c.image hσc).bddAbove
  have hB0' : ∀ k ∈ K₀, matrixHeight F n k ≤ B0 := fun k hk => hB0 ⟨k, hk, rfl⟩
  have hB00 : 0 ≤ B0 := (matrixHeight_nonneg _).trans (hB0' 1 K₀.one_mem)
  set I : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (ξ g ^ 2 * (1 + matrixHeight F n g) ^ (-d)) ∂μG
    with hIdef
  set X : ℝ≥0∞ := ENNReal.ofReal ((1 + B0) ^ d) * M * I with hXdef
  have hXtop : X ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop) hd.ne
  set Xc : ℝ≥0∞ := (μG K₀)⁻¹ * X with hXcdef
  have hXctop : Xc ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hK₀0) hXtop
  refine ⟨Xc.toReal * C, mul_nonneg ENNReal.toReal_nonneg hC0, fun t ht hD => ?_⟩
  set Y : ℝ≥0∞ := ENNReal.ofReal (C / Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
    (weylDiscriminant (t : GeneralLinear n F)))) with hYdef
  have hgoal : ENNReal.ofReal (Xc.toReal * C / Real.sqrt
      (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (t : GeneralLinear n F)))) =
      Xc * Y := by
    rw [mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hXctop]
  rw [hgoal]
  set w : GeneralLinear n F → ℝ := fun y => (1 + matrixHeight F n y) ^ (-d) with hwdef
  have hw0 : ∀ y, 0 ≤ w y := fun y => (Real.rpow_pos_of_pos (hpos y) _).le
  have hwc : Continuous w :=
    (continuous_const.add hσc).rpow_const fun y => Or.inl (hpos y).ne'
  have hwshift : ∀ k ∈ K₀, ∀ y, w (k * y) ≤ (1 + B0) ^ d * w y := by
    intro k hk y
    have hle : matrixHeight F n y ≤ B0 + matrixHeight F n (k * y) := by
      have := matrixHeight_mul_le (F := F) k⁻¹ (k * y)
      rw [inv_mul_cancel_left] at this
      linarith [hB0' k⁻¹ (K₀.inv_mem hk)]
    have hprod : 1 + matrixHeight F n y ≤ (1 + B0) * (1 + matrixHeight F n (k * y)) := by
      nlinarith [matrixHeight_nonneg (F := F) (k * y)]
    exact one_add_rpow_neg_le_of_le_mul (matrixHeight_nonneg _) (matrixHeight_nonneg _) hd0
      hprod
  set tt : GeneralLinear n F := (t : GeneralLinear n F) with htt
  let f : GeneralLinear n F → ℝ≥0∞ := fun y => ENNReal.ofReal (ξ (y⁻¹ * tt * y) * w y)
  let G2 : GeneralLinear n F → GeneralLinear n F → ℝ≥0∞ := fun k y =>
    ENNReal.ofReal ((1 + B0) ^ d) * ENNReal.ofReal (w y) *
      ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * tt * k) * y))
  have hG2m : Measurable (Function.uncurry G2) := by
    have hc : Continuous fun p : GeneralLinear n F × GeneralLinear n F =>
        ξ (p.2⁻¹ * (p.1⁻¹ * tt * p.1) * p.2) :=
      hξc.comp (by fun_prop)
    exact (measurable_const.mul (hwc.measurable.ennreal_ofReal.comp measurable_snd)).mul
      hc.measurable.ennreal_ofReal
  have hJ : μG K₀ * ∫⁻ y, f y ∂μG =
      ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ∫⁻ y, f (k * y) ∂μG ∂μG := by
    rw [setLIntegral_congr_fun hK₀m (fun k _ => lintegral_mul_left_eq_self f k),
      setLIntegral_const, mul_comm]
  have hstep1 : ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ∫⁻ y, f (k * y) ∂μG ∂μG ≤
      ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ∫⁻ y, G2 k y ∂μG ∂μG := by
    refine setLIntegral_mono' hK₀m fun k hk => lintegral_mono fun y => ?_
    change ENNReal.ofReal (ξ ((k * y)⁻¹ * tt * (k * y)) * w (k * y)) ≤
      ENNReal.ofReal ((1 + B0) ^ d) * ENNReal.ofReal (w y) *
        ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * tt * k) * y))
    have he : (k * y)⁻¹ * tt * (k * y) = y⁻¹ * (k⁻¹ * tt * k) * y := by group
    have hB1 : 0 ≤ (1 + B0) ^ d := Real.rpow_nonneg (by linarith) _
    rw [he, ← ENNReal.ofReal_mul hB1, ← ENNReal.ofReal_mul (mul_nonneg hB1 (hw0 y))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ξ (y⁻¹ * (k⁻¹ * tt * k) * y) * w (k * y)
        ≤ ξ (y⁻¹ * (k⁻¹ * tt * k) * y) * ((1 + B0) ^ d * w y) :=
          mul_le_mul_of_nonneg_left (hwshift k hk y) (hξ0 _)
      _ = _ := by ring
  have hstep2 : ∫⁻ k in (K₀ : Set (GeneralLinear n F)), ∫⁻ y, G2 k y ∂μG ∂μG =
      ∫⁻ y, ∫⁻ k in (K₀ : Set (GeneralLinear n F)), G2 k y ∂μG ∂μG :=
    lintegral_lintegral_swap hG2m.aemeasurable
  have hstep3 : ∀ y, ∫⁻ k in (K₀ : Set (GeneralLinear n F)), G2 k y ∂μG ≤
      ENNReal.ofReal ((1 + B0) ^ d) * M * Y *
        ENNReal.ofReal (ξ y ^ 2 * (1 + matrixHeight F n y) ^ (-d)) := by
    intro y
    have hm : Measurable fun k : GeneralLinear n F =>
        ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * tt * k) * y)) :=
      (hξc.comp (by fun_prop)).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ hm]
    calc ENNReal.ofReal ((1 + B0) ^ d) * ENNReal.ofReal (w y) *
          ∫⁻ k in (K₀ : Set (GeneralLinear n F)),
            ENNReal.ofReal (ξ (y⁻¹ * (k⁻¹ * tt * k) * y)) ∂μG
        ≤ ENNReal.ofReal ((1 + B0) ^ d) * ENNReal.ofReal (w y) *
          (Y * (ENNReal.ofReal (ξ y) * ENNReal.ofReal (ξ y) * M)) :=
          mul_le_mul_right (hinner t ht hD y) _
      _ = ENNReal.ofReal ((1 + B0) ^ d) * M * Y *
          ENNReal.ofReal (ξ y ^ 2 * (1 + matrixHeight F n y) ^ (-d)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), sq, ENNReal.ofReal_mul (hξ0 y)]
          change _ * ENNReal.ofReal (w y) * _ = _ * (_ * ENNReal.ofReal (w y))
          ring
  have hmain : μG K₀ * ∫⁻ y, f y ∂μG ≤ X * Y := by
    rw [hJ]
    refine hstep1.trans (hstep2.le.trans ((lintegral_mono hstep3).trans ?_))
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hMtop) ENNReal.ofReal_ne_top)]
    rw [hXdef]
    exact le_of_eq (by ring)
  have hfinal : μG K₀ * ∫⁻ y, f y ∂μG ≤ μG K₀ * (Xc * Y) := by
    rw [hXcdef, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hK₀0 hK₀top, one_mul]
    exact hmain
  exact (ENNReal.mul_le_mul_iff_right hK₀0 hK₀top).mp hfinal

end ConjugationIntegral

end Langlands.BaseChange
