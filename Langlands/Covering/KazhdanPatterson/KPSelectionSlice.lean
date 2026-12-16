import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTest
import Langlands.BaseChange.CuspForm

/-!
# Local selection on the determinant unit subgroup

The finite Fourier argument of `GeneralLinearDiscreteSeriesSelectionTestReduction`
applies to any normalized test selecting a single generic representation at fixed
central character. We retain its support, cuspidality and orbital properties.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.DiscreteSeriesSelection

open MeasureTheory HarmonicAnalysis Langlands.Global Langlands.QuotientIntegration
open Langlands.BaseChange Langlands.JacquetLanglands GeneralLinear
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (r : ℕ)

/-- A test selecting a representation up to unramified unitary twist, supported
on determinant units and nonzero on regular elliptic orbits near the identity. -/
def IsKPSelectionTest {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V) (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))) : Prop :=
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    (∀ g : GeneralLinear (r + 1) (v.adicCompletion K), φ g ≠ 0 → determinantNorm (v.adicCompletion K) (r + 1) g = 1) ∧
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) W)
      (hπ : IsAdmissible π), π.IsIrreducible → IsUnitarizable π →
      (∃ ψ : UnitaryAdditiveCharacter (v.adicCompletion K),
        Whittaker.IsGeneric ψ r π) →
      ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure],
        Character.distribution μ π hπ φ ≠ 0 →
        ∃ χ : (v.adicCompletion K)ˣ →* ℂˣ,
          (∀ t : (v.adicCompletion K)ˣ, Valued.v (t : v.adicCompletion K) = 1 → χ t = 1) ∧
          (∀ t : (v.adicCompletion K)ˣ, ‖(χ t : ℂ)‖ = 1) ∧
          Nonempty ((twist (χ.comp GeneralLinear.determinant) ρ).Equiv π)) ∧
    ∀ᶠ γ in nhds (1 : (GeneralLinear (r + 1) (v.adicCompletion K))), IsRegularElliptic γ →
      ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure] (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure]
        [μγ.IsMulRightInvariant] (νγ : Measure (LeftQuotient (glCentralizer γ))),
        IsCompatible (glCentralizer γ) μ μγ νγ → orbitalIntegral γ νγ ⇑φ ≠ 0

/-- Selection after cutting a normalized test down to determinant units. -/
def KPSelectionSliceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : FinitePlace K) (r : ℕ),
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V)
      (χ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)) →* ℂˣ), (∀ z, ‖(χ z : ℂ)‖ = 1) →
    ∀ (μ₀ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ₀.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
      IsDeterminantSliceNormalized χ ⇑f →
      (∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) W)
        (hσ : IsAdmissible σ), σ.IsIrreducible →
          (∃ ψ : UnitaryAdditiveCharacter (v.adicCompletion K), Whittaker.IsGeneric ψ r σ) →
          HasCentralCharacterRep σ χ →
          Character.distribution μ₀ σ hσ f ≠ 0 → Nonempty (σ.Equiv ρ)) →
      (∃ U ∈ nhds (1 : (GeneralLinear (r + 1) (v.adicCompletion K))), ∀ γ ∈ U, IsRegularElliptic γ →
        ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ₀ μγ νγ → orbitalIntegral γ νγ ⇑f ≠ 0) →
      ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K)), IsKPSelectionTest v r ρ φ ∧
        (HasVanishingConstantTerms ⇑f → HasVanishingConstantTerms ⇑φ)

theorem kpSelectionSlice : KPSelectionSliceStatement := by
  intro K _ _ v r V _ _ ρ χ hχ μ₀ _ f hnorm hselect horb
  obtain ⟨U₀, hU₀, horb⟩ := horb
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion K) (r + 1)
  -- the determinant slice
  let δ : (GeneralLinear (r + 1) (v.adicCompletion K)) →* Multiplicative ℤ :=
    (unitDegree v).comp determinant
  have hδnorm : ∀ g, δ g = 1 ↔ determinantNorm (v.adicCompletion K) (r + 1) g = 1 :=
    fun g => (determinantNorm_eq_one_iff v g).symm
  have hδopen : IsOpen (δ.ker : Set (GeneralLinear (r + 1) (v.adicCompletion K))) := by
    have : (δ.ker : Set (GeneralLinear (r + 1) (v.adicCompletion K))) =
        ((determinantNorm (v.adicCompletion K) (r + 1)).ker : Set _) := by
      ext g
      exact hδnorm g
    rw [this]
    exact isOpen_determinantNorm_ker _ _
  have hδc : Continuous δ := Weil.continuous_of_open_kernel δ hδopen
  let φ := ConcordanceLocalization.cutoff
    ((isClopen_discrete ({1} : Set (Multiplicative ℤ))).preimage hδc) f
  refine ⟨φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    apply (hδnorm g).mp
    by_contra h
    exact hg (by simp [φ, ConcordanceLocalization.cutoff_apply, h])
  · intro W _ _ π hπ hirrπ hunit hgen μ _ hne
    obtain ⟨ψ, hgen⟩ := hgen
    -- the unitary central character `ω` of `π` agrees with `χ` on the central `G¹`
    obtain ⟨cπ⟩ := unitarizableCentralCharacter π hπ hirrπ hunit
    let ω := cπ.character
    have hφcov : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)), δ z = 1 →
        ∀ g, φ (z * g) = (χ z : ℂ)⁻¹ * φ g := by
      intro z hz g
      have hdet : δ ((z : (GeneralLinear (r + 1) (v.adicCompletion K))) * g) = δ g := by
        rw [map_mul, hz, one_mul]
      have hzn : determinantNorm (v.adicCompletion K) (r + 1) z = 1 := (hδnorm z).mp hz
      change ConcordanceLocalization.cutoff _ f (_ * g) =
        (χ z : ℂ)⁻¹ * ConcordanceLocalization.cutoff _ f g
      rw [ConcordanceLocalization.cutoff_apply, ConcordanceLocalization.cutoff_apply]
      have hmem : ((z : (GeneralLinear (r + 1) (v.adicCompletion K))) * g ∈
          δ ⁻¹' ({1} : Set (Multiplicative ℤ))) ↔ g ∈ δ ⁻¹' ({1} : Set (Multiplicative ℤ)) := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hdet]
      by_cases hg : g ∈ δ ⁻¹' ({1} : Set (Multiplicative ℤ))
      · rw [ite_eq_left (hmem.mpr hg), ite_eq_left hg, hnorm.1 z hzn g]
      · rw [ite_eq_right (fun h => hg (hmem.mp h)), ite_eq_right hg, mul_zero]
    have hωχ : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)), δ z = 1 →
        ω z = χ z := by
      intro z hz
      apply Units.ext
      exact eq_of_distribution_ne_zero_of_leftCovariant μ π hπ φ z (ω z) (χ z) (χ z).ne_zero
        (hφcov z hz) (cπ.acts z) hne
    -- a central element of degree `r + 1`
    obtain ⟨a₁, ha₁⟩ := unitDegree_surjective v (Multiplicative.ofAdd (1 : ℤ))
    let s₁ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)) := scalarToCenter a₁
    have hδs₁ : δ s₁ = Multiplicative.ofAdd ((r + 1 : ℕ) : ℤ) := by
      change unitDegree v (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a₁)) = _
      rw [Matrix.GeneralLinearGroup.det_scalar, map_pow, ha₁, Fintype.card_fin, ← ofAdd_nsmul,
        nsmul_eq_mul, mul_one]
    have hdiv : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
        ((r + 1 : ℕ) : ℤ) ∣ (δ z).toAdd := by
      intro z
      have hz := z.property
      simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨a, ha⟩ := hz
      refine ⟨(unitDegree v a).toAdd, ?_⟩
      change (unitDegree v (Matrix.GeneralLinearGroup.det
        (z : (GeneralLinear (r + 1) (v.adicCompletion K))))).toAdd = _
      rw [← ha, Matrix.GeneralLinearGroup.det_scalar, map_pow, toAdd_pow, Fintype.card_fin,
        nsmul_eq_mul]
    -- an `(r+1)`-th root `c'` of `χ(s₁)/ω(s₁)` and a primitive `(r+1)`-th root of unity
    let cc : ℂˣ := χ s₁ / ω s₁
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (cc : ℂ) (Nat.succ_pos r)
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.succ_ne_zero r)] at hc'
      exact cc.ne_zero hc'.symm
    let c'u : ℂˣ := Units.mk0 c' hc'0
    have hζ := Complex.isPrimitiveRoot_exp (r + 1) (Nat.succ_ne_zero r)
    let ζu : ℂˣ := Units.mk0 _ (hζ.ne_zero (Nat.succ_ne_zero r))
    have hζu : IsPrimitiveRoot (ζu : ℂ) (r + 1) := hζ
    have hζnorm : ‖(ζu : ℂ)‖ = 1 := hζu.norm'_eq_one (Nat.succ_ne_zero r)
    have hc'norm : ‖(c'u : ℂ)‖ = 1 := by
      have h1 : ‖(c'u : ℂ)‖ ^ (r + 1) = 1 := by
        change ‖c'‖ ^ (r + 1) = 1
        rw [← norm_pow, hc', Units.val_div_eq_div_val, norm_div, hχ,
          cπ.norm_eq_one, div_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero r)).mp h1
    -- the characters `λ_k = (ζ^k c')^{deg}` of `K_vˣ`
    let lam : ℕ → (v.adicCompletion K)ˣ →* ℂˣ :=
      fun k => (zpowersHom ℂˣ (ζu ^ k * c'u)).comp (unitDegree v)
    have hloc : ∀ k : ℕ, IsLocallyConstant fun g : (GeneralLinear (r + 1) (v.adicCompletion K)) =>
        (((zpowersHom ℂˣ (ζu ^ k * c'u)).comp δ g : ℂˣ) : ℂ) := fun k =>
      (IsLocallyConstant.of_discrete
        (fun m : Multiplicative ℤ => ((zpowersHom ℂˣ (ζu ^ k * c'u) m : ℂˣ) : ℂ))).comp_continuous
        hδc
    have hker : ∀ k : ℕ, IsOpen (((lam k).comp (determinant (n := r + 1))).ker :
        Set (GeneralLinear (r + 1) (v.adicCompletion K))) := by
      intro k
      apply Subgroup.isOpen_mono _ hδopen
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      change zpowersHom ℂˣ (ζu ^ k * c'u) (δ g) = 1
      rw [hg, map_one]
    -- `(r+1) φ = ∑_k λ_k(det) f`, so some twist of `π` has nonvanishing character at `f`
    have hf : ∀ g, f g ≠ 0 → ((r + 1 : ℕ) : ℤ) ∣ (δ g).toAdd → δ g = 1 := by
      intro g hfg hj
      obtain ⟨j, hj⟩ := hj
      have h1 : δ (((s₁ ^ (-j) : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K))) :
          (GeneralLinear (r + 1) (v.adicCompletion K))) * g) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [map_mul, Subgroup.coe_zpow, map_zpow, hδs₁, toAdd_mul, toAdd_zpow, hj, toAdd_ofAdd,
          toAdd_one, smul_eq_mul]
        ring
      exact (hδnorm g).mpr (hnorm.2 _ g hfg ((hδnorm _).mp h1))
    have hsum := congrArg (Character.distribution μ π hπ)
      (sum_weightedTest_eq_smul_cutoff δ hδc hζu c'u hloc f hf)
    rw [map_sum, map_smul, smul_eq_mul] at hsum
    have hsum_ne : ∑ k ∈ Finset.range (r + 1), Character.distribution μ π hπ
        (Character.weightedTest ((zpowersHom ℂˣ (ζu ^ k * c'u)).comp δ) (hloc k) f) ≠ 0 := by
      rw [hsum]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    let σ := twist ((lam k).comp (determinant (n := r + 1))) π
    have hσ : IsAdmissible σ := (isAdmissible_twist_iff _ π (hker k)).mpr hπ
    have hσirr : σ.IsIrreducible := (isIrreducible_twist_iff _ π).mpr hirrπ
    have hσne : Character.distribution μ₀ σ hσ f ≠ 0 := by
      apply distribution_ne_zero_of_haar μ μ₀ σ hσ f
      have h := Character.distribution_twist_weightedTest μ π hπ ((lam k).comp (determinant (n := r + 1))) (hloc k)
        hσ f
      rw [h]
      exact hk
    -- the central character of `σ` is `χ`
    have hΛs₁ : ((lam k).comp (determinant (n := r + 1))) (s₁ : GeneralLinear (r + 1)
        (v.adicCompletion K)) * ω s₁ = χ s₁ := by
      change zpowersHom ℂˣ (ζu ^ k * c'u) (δ s₁) * ω s₁ = χ s₁
      have hζ1 : ζu ^ (r + 1) = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact hζu.pow_eq_one)
      have hc'1 : c'u ^ (r + 1) = cc := Units.ext (by
        rw [Units.val_pow_eq_pow_val]
        exact hc')
      rw [hδs₁, zpowersHom_apply, toAdd_ofAdd, zpow_natCast, mul_pow, ← pow_mul, mul_comm k,
        pow_mul, hζ1, one_pow, one_mul, hc'1, div_mul_cancel]
    have hcentral : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
        ((lam k).comp (determinant (n := r + 1))) (z : GeneralLinear (r + 1)
          (v.adicCompletion K)) * ω z = χ z := by
      intro z
      obtain ⟨j, hj⟩ := hdiv z
      obtain ⟨z₀, hz₀, rfl⟩ : ∃ z₀ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
          δ z₀ = 1 ∧ z = z₀ * s₁ ^ j := by
        refine ⟨z * s₁ ^ (-j), ?_, ?_⟩
        · apply Multiplicative.toAdd.injective
          rw [Subgroup.coe_mul, map_mul, Subgroup.coe_zpow, map_zpow, hδs₁, toAdd_mul, toAdd_zpow,
            hj, toAdd_ofAdd, toAdd_one, smul_eq_mul]
          ring
        · rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      have hΛz₀ : ((lam k).comp (determinant (n := r + 1))) (z₀ : GeneralLinear (r + 1)
          (v.adicCompletion K)) = 1 := by
        change zpowersHom ℂˣ (ζu ^ k * c'u) (δ z₀) = 1
        rw [hz₀, map_one]
      rw [Subgroup.coe_mul, Subgroup.coe_zpow, map_mul, map_zpow, map_mul, map_zpow, map_mul,
        map_zpow, hΛz₀, hωχ z₀ hz₀, ← hΛs₁, mul_zpow, one_mul]
      ac_rfl
    have hσcc : HasCentralCharacterRep σ χ := by
      intro z w
      change ((((lam k).comp (determinant (n := r + 1))) (z : GeneralLinear (r + 1)
          (v.adicCompletion K)) : ℂˣ) : ℂ) • (π z w) = (χ z : ℂ) • w
      rw [cπ.acts z w, smul_smul, ← Units.val_mul, hcentral z]
    obtain ⟨e⟩ := hselect W σ hσ hσirr
      ⟨ψ, isGeneric_twist_of_isOpen_ker (CompletionPadic.topologicalData v) ψ (lam k) π (hker k)
        hgen⟩ hσcc hσne
    -- conclusion with the unramified unitary character `λ_k⁻¹`
    have hnormu : ‖((ζu ^ k * c'u : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hζnorm, hc'norm, one_pow,
        one_mul]
    refine ⟨(lam k)⁻¹, ?_, ?_, ?_⟩
    · intro t ht
      rw [MonoidHom.inv_apply, inv_eq_one]
      change zpowersHom ℂˣ (ζu ^ k * c'u) (unitDegree v t) = 1
      rw [(unitDegree_eq_one_iff v t).mpr ht, map_one]
    · intro t
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
      change ‖((zpowersHom ℂˣ (ζu ^ k * c'u) (unitDegree v t) : ℂˣ) : ℂ)‖⁻¹ = 1
      rw [zpowersHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hnormu, one_zpow, inv_one]
    · exact ⟨(twistEquiv ((lam k)⁻¹.comp (determinant (n := r + 1))) e.symm).trans
        (equivOfRepresentationEq (twist_inv_twist ((lam k).comp (determinant (n := r + 1))) π))⟩
  · filter_upwards [hU₀, hδopen.mem_nhds (one_mem _)] with γ hγ hδγ
    intro hreg μ _ μγ _ _ νγ hνγ
    change δ γ ∈ ({1} : Set (Multiplicative ℤ)) at hδγ
    have hcut := ConcordanceLocalization.orbital_cutoff (MonoidHom.id _) δ hδc
      (isClopen_discrete ({1} : Set (Multiplicative ℤ))) (fun x g => by simp) γ νγ f
    rw [ite_eq_left hδγ] at hcut
    change orbitalIntegral γ νγ φ = orbitalIntegral γ νγ f at hcut
    rw [hcut]
    obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ≥0, a ≠ 0 ∧ μ = a • μ₀ :=
      ⟨Measure.haarScalarFactor μ μ₀, (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne',
        Measure.isMulLeftInvariant_eq_smul μ μ₀⟩
    subst ha
    have hcomp : IsCompatible (glCentralizer γ) μ₀ μγ (a⁻¹ • νγ) := by
      have h := isCompatible_nnreal_smul hνγ (inv_ne_zero ha0)
      rw [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h
      exact h
    have h := horb γ hγ hreg μγ _ hcomp
    rw [orbitalIntegral_nnreal_smul] at h
    exact right_ne_zero_of_mul h
  · intro hf B hB μ hμ
    classical
    obtain ⟨hi, hv⟩ := hf B hB μ hμ
    have hcut (x y : GeneralLinear (r + 1) (v.adicCompletion K)) :
        (fun z : B.unipotentSubgroup (v.adicCompletion K) => φ (x * z.val * y)) =
          if δ (x * y) = 1 then (fun z : B.unipotentSubgroup (v.adicCompletion K) => f (x * z.val * y))
          else 0 := by
      funext z
      have hz : δ z = 1 := by
        change unitDegree v (determinant z.val) = 1
        rw [B.determinant_eq_one_of_mem_unipotentSubgroup z.2, map_one]
      simp only [φ, ConcordanceLocalization.cutoff_apply, Set.mem_preimage, Set.mem_singleton_iff,
        map_mul, hz, mul_one]
      split <;> rfl
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · rw [hcut]
      split
      · exact hi x y
      · exact integrable_zero _ _ _
    · change ∫ z : B.unipotentSubgroup (v.adicCompletion K), φ (x * z.val * y) ∂μ = 0
      rw [hcut]
      split
      · exact hv x y
      · exact integral_zero _ _

/-- A discrete series selection test with a nonvanishing orbital germ. -/
theorem kpDiscreteSeriesSelection :
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V),
      IsAdmissible ρ → ρ.IsIrreducible → JacquetLanglands.IsSquareIntegrable ρ →
      ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K)), IsKPSelectionTest v r ρ φ := by
  intro V _ _ ρ hρ hirr hsq
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion K) (r + 1)
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  -- the unitary central character `χ` of `ρ`
  let := centralQuotientMeasurableSpace (v.adicCompletion K) (r + 1)
  have := centralQuotientBorelSpace (v.adicCompletion K) (r + 1)
  obtain ⟨μZ, hμZ⟩ := exists_isHaarMeasure_centralQuotient (v.adicCompletion K) (r + 1)
  obtain ⟨c, -⟩ := (hsq μZ).2
  let χ := c.character
  have hcc : HasCentralCharacterRep ρ χ := c.acts
  let μ₀ : Measure (GeneralLinear (r + 1) (v.adicCompletion K)) := Measure.haar
  obtain ⟨f, hpc, hind, hnorm, U₀, hU₀, horb⟩ :=
    determinantSlicePseudoCoefficientExistence (v.adicCompletion K) (r + 1)
      (Nat.succ_pos r) V ρ hρ hirr hsq χ hcc μ₀
  have hsel := nonempty_equiv_of_distribution_ne_zero.{0, 0}
    (CompletionPadic.topologicalData v) r V ρ hρ χ c.isOpen_ker c.norm_eq_one
  obtain ⟨φ, hφ, -⟩ := kpSelectionSlice K v r V ρ χ c.norm_eq_one μ₀ f hnorm
    (@hsel μ₀ (inferInstance : μ₀.IsHaarMeasure) f hpc hind) ⟨U₀, hU₀, horb⟩
  exact ⟨φ, hφ⟩

end Langlands.TraceFormula.DiscreteSeriesSelection
