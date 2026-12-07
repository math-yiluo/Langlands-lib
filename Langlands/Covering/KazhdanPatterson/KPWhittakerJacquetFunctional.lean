import Langlands.Covering.KazhdanPatterson.KPWhittakerStableIntegral

/-! # Jacquet functionals on a free surviving orbit -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure

universe uG uV

section CompactFourier

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
variable {U : Subgroup G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace U] [BorelSpace U]

omit [MeasurableSpace U] [BorelSpace U] in
private theorem hasCompactSupport_eval_of_subsingleton (H : Subgroup U) [Subsingleton H]
    (τ : Representation ℂ H V) (g : CompactFunctions H τ) :
    HasCompactSupport (eval H τ g.val) := by
  have hH : H = ⊥ := le_antisymm (fun q hq => Subgroup.mem_bot.mpr
    (congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : H) 1))) bot_le
  subst H
  have hc := g.property.image QuotientIntegration.trivialQuotientHomeomorph.continuous
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro q hq
  exact ⟨quotientMap ⊥ q, ⟨q, hq, rfl⟩, QuotientIntegration.trivialQuotientHomeomorph_mk q⟩

theorem integrable_compactFourierIntegrand (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    (θ : SmoothCharacter ℂ U) (H : Subgroup U) [Subsingleton H] (τ : Representation ℂ H V)
    (ℓ : V →ₗ[ℂ] ℂ) (g : CompactFunctions H τ) :
    Integrable (fun q => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q)) μ := by
  have hθ : IsLocallyConstant (fun q : U => (θ.toMonoidHom q⁻¹ : ℂ)) :=
    (isLocallyConstant_of_isOpen_ker θ.toMonoidHom θ.isOpen_ker).comp_continuous continuous_inv
  have hloc : IsLocallyConstant (fun q => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q)) :=
    hθ.mul ((eval_isLocallyConstant H τ g.val).comp ℓ)
  apply hloc.continuous.integrable_of_hasCompactSupport
  exact ((hasCompactSupport_eval_of_subsingleton H τ g).comp_left (map_zero ℓ)).mul_left

/-- The Fourier functional `g ↦ ∫ θ(q⁻¹) ℓ(g(q)) dq` on functions compactly induced from a
trivial stabilizer. -/
def compactFourierFunctional (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    (θ : SmoothCharacter ℂ U) (H : Subgroup U) [Subsingleton H] (τ : Representation ℂ H V)
    (ℓ : V →ₗ[ℂ] ℂ) : CompactFunctions H τ →ₗ[ℂ] ℂ where
  toFun g := ∫ q, (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q) ∂μ
  map_add' g h := by
    rw [← integral_add (integrable_compactFourierIntegrand μ θ H τ ℓ g)
      (integrable_compactFourierIntegrand μ θ H τ ℓ h)]
    congr 1
    funext q
    change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q + eval H τ h.val q) = _
    rw [map_add, mul_add]
  map_smul' a g := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext q
    change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (a • eval H τ g.val q) = _
    rw [map_smul, smul_eq_mul]
    ring

theorem compactFourierFunctional_apply (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    (θ : SmoothCharacter ℂ U) (H : Subgroup U) [Subsingleton H] (τ : Representation ℂ H V)
    (ℓ : V →ₗ[ℂ] ℂ) (g : CompactFunctions H τ) :
    compactFourierFunctional μ θ H τ ℓ g =
      ∫ q, (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q) ∂μ := rfl

theorem compactFourierFunctional_translate (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (θ : SmoothCharacter ℂ U) (H : Subgroup U) [Subsingleton H]
    (τ : Representation ℂ H V) (ℓ : V →ₗ[ℂ] ℂ) (u : U) (g : CompactFunctions H τ) :
    compactFourierFunctional μ θ H τ ℓ (compactInduced H τ u g) =
      (θ.toMonoidHom u : ℂ) * compactFourierFunctional μ θ H τ ℓ g := by
  let a := fun q : U => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q)
  have h : (fun q : U => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ (compactInduced H τ u g).val q)) =
      fun q => (θ.toMonoidHom u : ℂ) * a (q * u) := by
    funext q
    change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val (q * u)) =
      (θ.toMonoidHom u : ℂ) * ((θ.toMonoidHom (q * u)⁻¹ : ℂ) * ℓ (eval H τ g.val (q * u)))
    rw [← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [compactFourierFunctional_apply, h, integral_const_mul, integral_mul_right_eq_self]
  rfl

/-- The Fourier functional descended to the twisted coinvariants. -/
def compactFourierCoinvariant (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (θ : SmoothCharacter ℂ U) (H : Subgroup U) [Subsingleton H]
    (τ : Representation ℂ H V) (ℓ : V →ₗ[ℂ] ℂ) :
    Coinvariants (compactInduced H τ) (⊤ : Subgroup U)
        (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) →ₗ[ℂ] ℂ :=
  lift _ _ _ (compactFourierFunctional μ θ H τ ℓ) fun u g =>
    compactFourierFunctional_translate μ θ H τ ℓ u.val g

end CompactFourier

section OpenOrbit

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
variable {P U : Subgroup G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace U] [BorelSpace U]
variable {ρ : Representation ℂ P V} {θ : SmoothCharacter ℂ U} {w : G}

/-- The Jacquet functional attached to a linear form `ℓ` on the inducing space, on a smooth
induced representation localized onto a free surviving orbit. -/
def openOrbitJacquetFunctional (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (ℓ : V →ₗ[ℂ] ℂ) : SmoothFunctions P ρ →ₗ[ℂ] ℂ :=
  compactFourierCoinvariant μ θ (orbitStabilizer P U w) (ρ.comp (stabilizerToInducing P U w)) ℓ ∘ₗ
    e.equiv.toLinearMap ∘ₗ mk (smoothInduced P ρ) U θ.toMonoidHom

theorem openOrbitJacquetFunctional_of_equiv
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (ℓ : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ)
    (g : CompactFunctions (orbitStabilizer P U w) (ρ.comp (stabilizerToInducing P U w)))
    (hg : e.equiv (mk _ U θ.toMonoidHom f) = mk _ (⊤ : Subgroup U)
      (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) g) :
    openOrbitJacquetFunctional e μ ℓ f =
      ∫ q, (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval _ _ g.val q) ∂μ := by
  change compactFourierCoinvariant μ θ _ _ ℓ (e.equiv (mk _ U θ.toMonoidHom f)) = _
  rw [hg]
  rfl

theorem openOrbitJacquetFunctional_translate
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (ℓ : V →ₗ[ℂ] ℂ) (u : U) (f : SmoothFunctions P ρ) :
    openOrbitJacquetFunctional e μ ℓ (smoothInduced P ρ (u : G) f) =
      (θ.toMonoidHom u : ℂ) * openOrbitJacquetFunctional e μ ℓ f := by
  change compactFourierCoinvariant μ θ _ _ ℓ (e.equiv (mk _ U θ.toMonoidHom _)) =
    (θ.toMonoidHom u : ℂ) * compactFourierCoinvariant μ θ _ _ ℓ (e.equiv (mk _ U θ.toMonoidHom f))
  rw [mk_apply_subgroup, map_smul, map_smul, smul_eq_mul]

theorem openOrbitJacquetFunctional_add
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (ℓ ℓ' : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ) :
    openOrbitJacquetFunctional e μ (ℓ + ℓ') f =
      openOrbitJacquetFunctional e μ ℓ f + openOrbitJacquetFunctional e μ ℓ' f := by
  obtain ⟨g, hg⟩ := mk_surjective _ (⊤ : Subgroup U)
    (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) (e.equiv (mk _ U θ.toMonoidHom f))
  simp only [openOrbitJacquetFunctional_of_equiv e μ _ f g hg.symm]
  rw [← integral_add (integrable_compactFourierIntegrand μ θ _ _ ℓ g)
    (integrable_compactFourierIntegrand μ θ _ _ ℓ' g)]
  congr 1
  funext q
  rw [LinearMap.add_apply, mul_add]

theorem openOrbitJacquetFunctional_smul
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)] (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (c : ℂ) (ℓ : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ) :
    openOrbitJacquetFunctional e μ (c • ℓ) f = c * openOrbitJacquetFunctional e μ ℓ f := by
  obtain ⟨g, hg⟩ := mk_surjective _ (⊤ : Subgroup U)
    (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) (e.equiv (mk _ U θ.toMonoidHom f))
  simp only [openOrbitJacquetFunctional_of_equiv e μ _ f g hg.symm]
  rw [← integral_const_mul]
  congr 1
  funext q
  rw [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- All sufficiently large truncated Jacquet integrals equal the Jacquet functional, with a
single cutoff for every linear form. -/
theorem truncatedJacquetIntegral_eventually_eq_openOrbitJacquetFunctional
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)]
    (hlim : IsLimitOfCompactSubgroups U)
    (K₀ : OpenSubgroup U) (hK₀ : IsCompact (K₀ : Set U))
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    (f : SmoothFunctions P ρ) :
    ∃ B : OpenSubgroup U, IsCompact (B : Set U) ∧
      ∀ (K : OpenSubgroup U), B ≤ K → ∀ (hK : IsCompact (K : Set U)) (ℓ : V →ₗ[ℂ] ℂ),
        truncatedJacquetIntegral ρ θ w μ K hK ℓ f = openOrbitJacquetFunctional e μ ℓ f := by
  obtain ⟨g, hg⟩ := mk_surjective _ (⊤ : Subgroup U)
    (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) (e.equiv (mk _ U θ.toMonoidHom f))
  obtain ⟨B, hB, hstab⟩ :=
    truncatedJacquetIntegral_stabilizes ρ θ w e hlim K₀ hK₀ μ f g hg.symm
  refine ⟨B, hB, fun K hBK hK ℓ => ?_⟩
  rw [hstab K hBK hK ℓ, openOrbitJacquetFunctional_of_equiv e μ ℓ f g hg.symm]

/-- Test vectors: for a compact open subgroup `K` on which `θ` is trivial and a vector `v`,
some smooth function restricts on the open cell to `v` times the indicator of `K`, and every
Jacquet functional takes the value `μ(K) ℓ(v)` on it. -/
theorem exists_openOrbitJacquetFunctional_eq_measure_mul
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    (K : OpenSubgroup U) (hK : IsCompact (K : Set U)) (hθK : ∀ k ∈ K, θ.toMonoidHom k = 1)
    (v : V) :
    ∃ f : SmoothFunctions P ρ,
      (∀ q : U, eval P ρ f (w⁻¹ * (q : G)) = (K : Set U).indicator (fun _ => v) q) ∧
      ∀ ℓ : V →ₗ[ℂ] ℂ, openOrbitJacquetFunctional e μ ℓ f = (μ (K : Set U)).toReal * ℓ v := by
  let H := orbitStabilizer P U w
  let τ := ρ.comp (stabilizerToInducing P U w)
  have hv : v ∈ fixedVectors τ (conjOpenSubgroup H K 1).toSubgroup := by
    intro h
    have h1 : (h : H) = 1 := Subsingleton.elim _ _
    change τ (h : H) v = v
    rw [h1, map_one]
    rfl
  let g := compactDoubleCosetSection H τ K hK 1 v hv
  have hgeval (q : U) : eval H τ g.val q = (K : Set U).indicator (fun _ => v) q := by
    by_cases hq : q ∈ K
    · rw [Set.indicator_of_mem hq]
      simpa using compactDoubleCosetSection_apply H τ K hK 1 v hv 1 ⟨q, hq⟩
    · rw [Set.indicator_of_notMem hq]
      by_contra hne
      obtain ⟨l, hl, he⟩ :=
        compactDoubleCosetSection_support_subset H τ K hK 1 v hv ⟨q, hne, rfl⟩
      have hq' : q * (1 * l)⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      have h1 : q * (1 * l)⁻¹ = 1 :=
        congrArg Subtype.val (Subsingleton.elim (⟨_, hq'⟩ : H) 1)
      rw [one_mul, mul_inv_eq_one] at h1
      exact hq (h1 ▸ hl)
  obtain ⟨f, hf, heval⟩ := e.lift_compact g
  refine ⟨f, fun q => (heval q).symm.trans (hgeval q), fun ℓ => ?_⟩
  rw [openOrbitJacquetFunctional_of_equiv e μ ℓ f g hf]
  have hint : (fun q : U => (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q)) =
      (K : Set U).indicator (fun _ => ℓ v) := by
    funext q
    rw [hgeval q]
    by_cases hq : q ∈ K
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq,
        hθK _ (K.toSubgroup.inv_mem hq), Units.val_one, one_mul]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero, mul_zero]
  change ∫ q, (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval H τ g.val q) ∂μ = _
  rw [hint, integral_indicator K.isOpen.measurableSet, setIntegral_const, Complex.real_smul,
    measureReal_def]

/-- Distinct linear forms give distinct Jacquet functionals, given a compact open subgroup of
positive measure on which `θ` is trivial. -/
theorem openOrbitJacquetFunctional_injective
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    (K : OpenSubgroup U) (hK : IsCompact (K : Set U)) (hθK : ∀ k ∈ K, θ.toMonoidHom k = 1)
    (hμK : μ (K : Set U) ≠ 0) :
    Function.Injective (openOrbitJacquetFunctional e μ) := by
  intro ℓ ℓ' h
  ext v
  obtain ⟨f, -, hf⟩ := exists_openOrbitJacquetFunctional_eq_measure_mul e μ K hK hθK v
  have hpos : (μ (K : Set U)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hμK, (hK.measure_lt_top).ne⟩
  have hv := LinearMap.congr_fun h f
  rw [hf ℓ, hf ℓ'] at hv
  exact mul_left_cancel₀ (by exact_mod_cast hpos) hv

end OpenOrbit

end Langlands.KazhdanPatterson
