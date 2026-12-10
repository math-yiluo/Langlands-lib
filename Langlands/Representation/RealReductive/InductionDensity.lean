import Langlands.Representation.RealReductive.InductionRepresentation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous covariant functions are dense in the compact picture

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K = R.maximalCompact` and normalized Haar measure `dk = R.maximalCompactHaar`, let
`P : ParabolicPair R` be a parabolic pair with `M = P.zeroLeviSubgroup`, and let `σ` be a Hilbert
representation of `M` on `E = σ.Space`. The compact picture of the normalized induced
representation (Knapp 1986, Ch. VII, printed p. 169) is the closed subspace
`V = P.normalizedInductionCompact σ` of `L²(K, E)` of the classes `f` with
`f(k m) = σ(m)⁻¹ f(k)` for almost every `k`, for each `m ∈ K ∩ M` (module `Induction`).

This module proves that the continuous functions `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for all
`k ∈ K` and `m ∈ K ∩ M` (`P.IsCompactCovariant σ ψ`, module `InductionExtension`) are dense in `V`
(`exists_isCompactCovariant_dist_lt`).

The proof averages over the compact group `K ∩ M` (`compactLevi`) with its normalized Haar
measure `dm` (`compactLeviHaar`):
`(A φ)(k) = ∫_{K ∩ M} σ(m) φ(k m) dm` (`compactAverage`). For continuous `φ` the function `A φ`
is continuous and covariant, by the left invariance of `dm`. The representation `σ` need not be
unitary, but the operators `σ(m)`, `m ∈ K ∩ M`, are bounded by a constant `C`
(`exists_norm_compactLevi_le`, by the Banach–Steinhaus theorem). With the operators
`T_m f = σ(m) f(· m)` on `L²(K, E)` (`compactLeviTranslate`), which fix `V` pointwise, Fubini's
theorem gives `⟪A φ, g⟫ = ∫_{K ∩ M} ⟪T_m φ, g⟫ dm` for `g ∈ L²(K, E)`, hence
`‖A φ - f‖ ≤ C ‖φ - f‖` for `f ∈ V` (`norm_toLp_compactAverage_sub_le`). Density then follows
from the density of the continuous functions in `L²(K, E)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter
open scoped InnerProductSpace

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The compact group `K ∩ M`, as a subgroup of `K`. -/
def compactLevi : Subgroup R.maximalCompact :=
  P.zeroLeviSubgroup.comap R.maximalCompact.subtype

theorem isClosed_compactLevi : IsClosed (P.compactLevi : Set R.maximalCompact) := by
  have h : (P.compactLevi : Set R.maximalCompact) =
      Subtype.val ⁻¹' (P.inducingSubgroup : Set G) := by
    ext k
    exact ⟨fun hk => P.leviSubgroup_le_inducingSubgroup hk.1,
      fun hk => P.mem_zeroLeviSubgroup_of_mem_inducing k.2 hk⟩
  rw [h]
  exact P.isClosed_inducingSubgroup.preimage continuous_subtype_val

instance compactSpace_compactLevi : CompactSpace P.compactLevi :=
  isCompact_iff_compactSpace.mp P.isClosed_compactLevi.isCompact

instance secondCountableTopology_compactLevi : SecondCountableTopology P.compactLevi :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The Borel σ-algebra of `K ∩ M`. -/
@[reducible] def compactLeviMeasurableSpace : MeasurableSpace P.compactLevi :=
  borel P.compactLevi

attribute [local instance] compactLeviMeasurableSpace

theorem compactLeviBorelSpace : BorelSpace P.compactLevi :=
  ⟨rfl⟩

attribute [local instance] compactLeviBorelSpace

/-- The normalized Haar measure `dm` of the compact group `K ∩ M`. -/
def compactLeviHaar : Measure P.compactLevi :=
  Measure.haarMeasure ⊤

instance isHaarMeasure_compactLeviHaar : P.compactLeviHaar.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance isProbabilityMeasure_compactLeviHaar : IsProbabilityMeasure P.compactLeviHaar :=
  ⟨by
    have h := Measure.haarMeasure_self (G := P.compactLevi) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- The inclusion `K ∩ M → M`. -/
def compactLeviToZeroLevi : P.compactLevi →* P.zeroLeviSubgroup :=
  (R.maximalCompact.subtype.comp P.compactLevi.subtype).codRestrict _ fun m => m.2

@[simp]
theorem coe_compactLeviToZeroLevi (m : P.compactLevi) :
    (P.compactLeviToZeroLevi m : G) = ((m : R.maximalCompact) : G) :=
  rfl

theorem continuous_compactLeviToZeroLevi : Continuous P.compactLeviToZeroLevi :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

theorem continuous_compactLevi_apply :
    Continuous fun p : P.compactLevi × σ.Space => σ.action (P.compactLeviToZeroLevi p.1) p.2 :=
  σ.continuous_action.comp
    ((P.continuous_compactLeviToZeroLevi.comp continuous_fst).prodMk continuous_snd)

/-- The operators `σ(m)`, `m ∈ K ∩ M`, are uniformly bounded (Banach–Steinhaus). -/
theorem exists_norm_compactLevi_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : P.compactLevi, ‖σ.action (P.compactLeviToZeroLevi m)‖ ≤ C := by
  have h : ∀ v : σ.Space, ∃ C, ∀ m : P.compactLevi,
      ‖σ.action (P.compactLeviToZeroLevi m) v‖ ≤ C := fun v => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (f := fun m : P.compactLevi => σ.action (P.compactLeviToZeroLevi m) v)
      ((P.continuous_compactLevi_apply σ).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    exact ⟨C, fun m => hC m (Set.mem_univ _)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus h
  exact ⟨max C 0, le_max_right _ _, fun m => (hC m).trans (le_max_left _ _)⟩

/-- **The average over `K ∩ M`** of a continuous `φ : K → E`:
`(A φ)(k) = ∫_{K ∩ M} σ(m) φ(k m) dm`. -/
def compactAverage (φ : C(R.maximalCompact, σ.Space)) (k : R.maximalCompact) : σ.Space :=
  ∫ m : P.compactLevi, σ.action (P.compactLeviToZeroLevi m) (φ (k * m)) ∂P.compactLeviHaar

theorem continuous_compactAverage_integrand (φ : C(R.maximalCompact, σ.Space)) :
    Continuous fun p : R.maximalCompact × P.compactLevi =>
      σ.action (P.compactLeviToZeroLevi p.2) (φ (p.1 * p.2)) :=
  (P.continuous_compactLevi_apply σ).comp (continuous_snd.prodMk
    (φ.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))

theorem integrable_compactAverage_integrand (φ : C(R.maximalCompact, σ.Space))
    (k : R.maximalCompact) :
    Integrable (fun m : P.compactLevi => σ.action (P.compactLeviToZeroLevi m) (φ (k * m)))
      P.compactLeviHaar :=
  ((P.continuous_compactAverage_integrand σ φ).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem continuous_compactAverage (φ : C(R.maximalCompact, σ.Space)) :
    Continuous (P.compactAverage σ φ) := by
  have h := continuous_parametric_integral_of_continuous (μ := P.compactLeviHaar)
    (f := fun (k : R.maximalCompact) (m : P.compactLevi) =>
      σ.action (P.compactLeviToZeroLevi m) (φ (k * m)))
    (P.continuous_compactAverage_integrand σ φ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  unfold compactAverage
  exact h

/-- The average over `K ∩ M`, as a continuous function. -/
def compactAverageMap (φ : C(R.maximalCompact, σ.Space)) : C(R.maximalCompact, σ.Space) :=
  ⟨P.compactAverage σ φ, P.continuous_compactAverage σ φ⟩

theorem action_action_inv (m : P.zeroLeviSubgroup) (v : σ.Space) :
    σ.action m (σ.action m⁻¹ v) = v := by
  change (σ.action m * σ.action m⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The average over `K ∩ M` is covariant: `(A φ)(k m) = σ(m)⁻¹ (A φ)(k)` on `K ∩ M`. -/
theorem isCompactCovariant_compactAverage (φ : C(R.maximalCompact, σ.Space)) :
    P.IsCompactCovariant σ (P.compactAverage σ φ) := by
  intro k m hk hm
  set m' : P.compactLevi := ⟨⟨m, hk⟩, hm⟩
  have hm' : P.compactLeviToZeroLevi m' = ⟨m, hm⟩ := rfl
  let h : P.compactLevi → σ.Space := fun x =>
    σ.action (P.compactLeviToZeroLevi (m'⁻¹ * x)) (φ (k * x))
  have h1 : ∀ x : P.compactLevi, h (m' * x) =
      σ.action (P.compactLeviToZeroLevi x) (φ (k * ⟨m, hk⟩ * x)) := fun x => by
    simp only [h, inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]
    rfl
  have h2 : ∀ x : P.compactLevi, h x =
      σ.action ⟨m, hm⟩⁻¹ (σ.action (P.compactLeviToZeroLevi x) (φ (k * x))) := fun x => by
    simp only [h, map_mul, map_inv, hm']
    rfl
  calc P.compactAverage σ φ (k * ⟨m, hk⟩)
      = ∫ x, h (m' * x) ∂P.compactLeviHaar := by
        simp only [compactAverage, h1]
    _ = ∫ x, h x ∂P.compactLeviHaar := integral_mul_left_eq_self h m'
    _ = ∫ x, σ.action ⟨m, hm⟩⁻¹ (σ.action (P.compactLeviToZeroLevi x) (φ (k * x)))
          ∂P.compactLeviHaar := by simp only [h2]
    _ = σ.action ⟨m, hm⟩⁻¹ (P.compactAverage σ φ k) :=
        (σ.action ⟨m, hm⟩⁻¹).integral_comp_comm (P.integrable_compactAverage_integrand σ φ k)

/-- The operator `f ↦ σ(m) f(· m)` on `L²(K, E)`, for `m ∈ K ∩ M`. -/
def compactLeviTranslate (m : P.compactLevi) :
    Lp σ.Space 2 R.maximalCompactHaar →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
  (σ.action (P.compactLeviToZeroLevi m)).compLpL 2 R.maximalCompactHaar ∘L
    (Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (· * (m : R.maximalCompact))
      (R.measurePreserving_mul_right_maximalCompactHaar m)).toContinuousLinearMap

theorem coeFn_compactLeviTranslate (m : P.compactLevi) (f : Lp σ.Space 2 R.maximalCompactHaar) :
    P.compactLeviTranslate σ m f =ᵐ[R.maximalCompactHaar]
      fun k => σ.action (P.compactLeviToZeroLevi m) (f (k * m)) := by
  have h1 := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := R.maximalCompactHaar)
    (σ.action (P.compactLeviToZeroLevi m))
    (Lp.compMeasurePreserving (· * (m : R.maximalCompact))
      (R.measurePreserving_mul_right_maximalCompactHaar m) f)
  have h2 := Lp.coeFn_compMeasurePreserving f (R.measurePreserving_mul_right_maximalCompactHaar m)
  refine h1.trans ?_
  filter_upwards [h2] with k hk
  rw [hk]
  rfl

theorem norm_compactLeviTranslate_le {C : ℝ}
    (hC : ∀ m : P.compactLevi, ‖σ.action (P.compactLeviToZeroLevi m)‖ ≤ C)
    (m : P.compactLevi) (f : Lp σ.Space 2 R.maximalCompactHaar) :
    ‖P.compactLeviTranslate σ m f‖ ≤ C * ‖f‖ := by
  have h := (σ.action (P.compactLeviToZeroLevi m)).norm_compLpL_le (p := 2)
    (μ := R.maximalCompactHaar)
  calc ‖P.compactLeviTranslate σ m f‖
      = ‖(σ.action (P.compactLeviToZeroLevi m)).compLpL 2 R.maximalCompactHaar
          (Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (· * (m : R.maximalCompact))
            (R.measurePreserving_mul_right_maximalCompactHaar m) f)‖ := rfl
    _ ≤ ‖(σ.action (P.compactLeviToZeroLevi m)).compLpL 2 R.maximalCompactHaar‖ *
          ‖Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (· * (m : R.maximalCompact))
            (R.measurePreserving_mul_right_maximalCompactHaar m) f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖f‖ := by
        rw [LinearIsometry.norm_map]
        exact mul_le_mul_of_nonneg_right (h.trans (hC m)) (norm_nonneg _)

/-- The operators `T_m` fix the compact picture pointwise. -/
theorem compactLeviTranslate_of_mem {f : Lp σ.Space 2 R.maximalCompactHaar}
    (hf : f ∈ P.normalizedInductionCompact σ) (m : P.compactLevi) :
    P.compactLeviTranslate σ m f = f := by
  have hV := (mem_normalizedInductionCompact_iff f).mp hf (m : R.maximalCompact) m.2
  apply Lp.ext
  filter_upwards [P.coeFn_compactLeviTranslate σ m f, hV] with k h1 h2
  rw [h1, h2]
  exact P.action_action_inv σ _ _

theorem inner_compactLeviTranslate_toLp (φ : C(R.maximalCompact, σ.Space)) (m : P.compactLevi)
    (g : Lp σ.Space 2 R.maximalCompactHaar) :
    ⟪P.compactLeviTranslate σ m (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ), g⟫_ℂ =
      ∫ k, ⟪σ.action (P.compactLeviToZeroLevi m) (φ (k * m)), g k⟫_ℂ ∂R.maximalCompactHaar := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hφ := ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) φ
  have hφ' := (R.measurePreserving_mul_right_maximalCompactHaar m).quasiMeasurePreserving.ae_eq_comp
    hφ
  filter_upwards [P.coeFn_compactLeviTranslate σ m (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ),
    hφ'] with k h1 h2
  rw [h1]
  simp only [Function.comp_apply] at h2
  rw [h2]

theorem integrable_compactAverage_inner (φ : C(R.maximalCompact, σ.Space))
    (g : Lp σ.Space 2 R.maximalCompactHaar) :
    Integrable (Function.uncurry fun (k : R.maximalCompact) (m : P.compactLevi) =>
        ⟪σ.action (P.compactLeviToZeroLevi m) (φ (k * m)), g k⟫_ℂ)
      (R.maximalCompactHaar.prod P.compactLeviHaar) := by
  obtain ⟨C, hC0, hC⟩ := P.exists_norm_compactLevi_le σ
  have hg1 : Integrable (fun k => ‖g k‖) R.maximalCompactHaar :=
    ((Lp.memLp g).integrable one_le_two).norm
  refine Integrable.mono' ((hg1.comp_fst P.compactLeviHaar).const_mul (C * ‖φ‖)) ?_ ?_
  · exact ((P.continuous_compactAverage_integrand σ φ).aestronglyMeasurable).inner
      (Lp.stronglyMeasurable g).comp_fst.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry]
    calc ‖⟪σ.action (P.compactLeviToZeroLevi p.2) (φ (p.1 * p.2)), g p.1⟫_ℂ‖
        ≤ ‖σ.action (P.compactLeviToZeroLevi p.2) (φ (p.1 * p.2))‖ * ‖g p.1‖ :=
          norm_inner_le_norm _ _
      _ ≤ (C * ‖φ‖) * ‖g p.1‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hC _) (φ.norm_coe_le_norm _) (norm_nonneg _) hC0)

theorem integrable_inner_compactLeviTranslate (φ : C(R.maximalCompact, σ.Space))
    (g : Lp σ.Space 2 R.maximalCompactHaar) :
    Integrable (fun m => ⟪P.compactLeviTranslate σ m
      (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ), g⟫_ℂ) P.compactLeviHaar := by
  refine (P.integrable_compactAverage_inner σ φ g).integral_prod_right.congr
    (Filter.Eventually.of_forall fun m => ?_)
  exact (P.inner_compactLeviTranslate_toLp σ φ m g).symm

/-- The inner product of the average with `g` is the average of the inner products. -/
theorem inner_toLp_compactAverage (φ : C(R.maximalCompact, σ.Space))
    (g : Lp σ.Space 2 R.maximalCompactHaar) :
    ⟪ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ), g⟫_ℂ =
      ∫ m, ⟪P.compactLeviTranslate σ m (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ), g⟫_ℂ
        ∂P.compactLeviHaar := by
  rw [L2.inner_def]
  calc ∫ k, ⟪(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ)) k, g k⟫_ℂ
        ∂R.maximalCompactHaar
      = ∫ k, ∫ m, ⟪σ.action (P.compactLeviToZeroLevi m) (φ (k * m)), g k⟫_ℂ ∂P.compactLeviHaar
          ∂R.maximalCompactHaar := by
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ)
          (P.compactAverageMap σ φ)] with k hk
        rw [hk, ← inner_conj_symm]
        change (starRingEnd ℂ) ⟪g k, ∫ m : P.compactLevi,
          σ.action (P.compactLeviToZeroLevi m) (φ (k * m)) ∂P.compactLeviHaar⟫_ℂ = _
        rw [← integral_inner (𝕜 := ℂ) (P.integrable_compactAverage_integrand σ φ k) (g k),
          ← integral_conj]
        simp_rw [inner_conj_symm]
    _ = ∫ m, ∫ k, ⟪σ.action (P.compactLeviToZeroLevi m) (φ (k * m)), g k⟫_ℂ
          ∂R.maximalCompactHaar ∂P.compactLeviHaar :=
        integral_integral_swap (P.integrable_compactAverage_inner σ φ g)
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
        exact (P.inner_compactLeviTranslate_toLp σ φ m g).symm

/-- **The `L²` estimate for the average**: for `f` in the compact picture and continuous `φ`,
`‖A φ - f‖ ≤ C ‖φ - f‖` in `L²(K, E)`, where `C` bounds `‖σ(m)‖` on `K ∩ M`. -/
theorem norm_toLp_compactAverage_sub_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : P.compactLevi, ‖σ.action (P.compactLeviToZeroLevi m)‖ ≤ C)
    (φ : C(R.maximalCompact, σ.Space)) {f : Lp σ.Space 2 R.maximalCompactHaar}
    (hf : f ∈ P.normalizedInductionCompact σ) :
    ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ) - f‖ ≤
      C * ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ - f‖ := by
  set Φ := ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ with hΦ
  set h := Φ - f with hh
  set g := ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ) - f with hg
  have hT : ∀ m, P.compactLeviTranslate σ m h = P.compactLeviTranslate σ m Φ - f := fun m => by
    rw [hh, map_sub, P.compactLeviTranslate_of_mem σ hf]
  have hfg : ⟪f, g⟫_ℂ = ∫ _m : P.compactLevi, ⟪f, g⟫_ℂ ∂P.compactLeviHaar := by
    simp
  have hgg : ⟪g, g⟫_ℂ = ∫ m, ⟪P.compactLeviTranslate σ m h, g⟫_ℂ ∂P.compactLeviHaar := by
    calc ⟪g, g⟫_ℂ = ⟪ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ), g⟫_ℂ -
          ⟪f, g⟫_ℂ := by rw [hg, inner_sub_left]
      _ = ∫ m, ⟪P.compactLeviTranslate σ m Φ, g⟫_ℂ ∂P.compactLeviHaar -
          ∫ _m : P.compactLevi, ⟪f, g⟫_ℂ ∂P.compactLeviHaar := by
        rw [P.inner_toLp_compactAverage σ φ g, ← hfg]
      _ = ∫ m, (⟪P.compactLeviTranslate σ m Φ, g⟫_ℂ - ⟪f, g⟫_ℂ) ∂P.compactLeviHaar :=
        (integral_sub (P.integrable_inner_compactLeviTranslate σ φ g) (integrable_const _)).symm
      _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
        simp only [hT, inner_sub_left]
  have hbound : ‖⟪g, g⟫_ℂ‖ ≤ C * ‖h‖ * ‖g‖ := by
    rw [hgg]
    have := norm_integral_le_of_norm_le_const (μ := P.compactLeviHaar)
      (f := fun m => ⟪P.compactLeviTranslate σ m h, g⟫_ℂ) (C := C * ‖h‖ * ‖g‖)
      (Filter.Eventually.of_forall fun m =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (P.norm_compactLeviTranslate_le σ hC m h) (norm_nonneg _)))
    simpa using this
  have hsq : ‖g‖ ^ 2 ≤ C * ‖h‖ * ‖g‖ := by
    have h1 : ‖⟪g, g⟫_ℂ‖ = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← h1]
    exact hbound
  have hg0 := norm_nonneg g
  have hCh := mul_nonneg hC0 (norm_nonneg h)
  nlinarith

/-- **Continuous covariant functions are dense in the compact picture.** -/
theorem exists_isCompactCovariant_dist_lt {f : Lp σ.Space 2 R.maximalCompactHaar}
    (hf : f ∈ P.normalizedInductionCompact σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(R.maximalCompact, σ.Space), P.IsCompactCovariant σ ψ ∧
      dist (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ) f < ε := by
  obtain ⟨C, hC0, hC⟩ := P.exists_norm_compactLevi_le σ
  have : R.maximalCompactHaar.Regular := Measure.regular_haarMeasure
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange (E := σ.Space) (𝕜 := ℂ) (μ := R.maximalCompactHaar)
      (p := 2) ENNReal.ofNat_ne_top) f (ε / (C + 1)) (by positivity)
  refine ⟨P.compactAverageMap σ φ, P.isCompactCovariant_compactAverage σ φ, ?_⟩
  rw [dist_eq_norm]
  have hφ' : ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ - f‖ < ε / (C + 1) := by
    rw [← dist_eq_norm, dist_comm]
    exact hφ
  calc ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.compactAverageMap σ φ) - f‖
      ≤ C * ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ φ - f‖ :=
        P.norm_toLp_compactAverage_sub_le σ hC0 hC φ hf
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hφ'.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- A closed subspace of `L²(K, E)` containing the classes of the continuous covariant functions
contains the compact picture. -/
theorem normalizedInductionCompact_le_of_forall
    {W : Submodule ℂ (Lp σ.Space 2 R.maximalCompactHaar)}
    (hW : IsClosed (W : Set (Lp σ.Space 2 R.maximalCompactHaar)))
    (h : ∀ ψ : C(R.maximalCompact, σ.Space), P.IsCompactCovariant σ ψ →
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ ∈ W) :
    P.normalizedInductionCompact σ ≤ W := by
  intro f hf
  rw [← SetLike.mem_coe, ← hW.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ψ, hψ, hd⟩ := P.exists_isCompactCovariant_dist_lt σ hf hε
  exact ⟨_, h ψ hψ, by rwa [dist_comm]⟩

end ParabolicPair

end Langlands.RealReductive
