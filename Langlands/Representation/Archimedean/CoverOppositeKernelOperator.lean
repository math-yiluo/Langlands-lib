import Langlands.Representation.Archimedean.CoverOppositeKernelEstimate

/-!
# The normalized split kernel as an operator

The compact kernel is continuous linear in its input, commutes with left
compact translations, and produces right Levi-covariant sections. After
changing variables it is an integral of translates of the induced section.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}

local notation "K" => R.coverMaximalCompact p
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)

/-- The compact restriction of the left translate of an induced section. -/
def inducedSmoothTranslateCompact (F : P.inducedSmooth p σ ν) (g : E) : C(K, V) :=
  ⟨fun k => F.val (g⁻¹ * (k : E)), by
    obtain ⟨D, hD, hc, _⟩ := F.property.1
    rw [← hD]
    exact (hc []).comp (continuous_const.mul continuous_subtype_val)⟩

omit [CompleteSpace V] in
include hp in
/-- Restricting a translated induced section preserves compact Levi covariance. -/
theorem inducedSmoothTranslateCompact_mul_coverM (F : P.inducedSmooth p σ ν) (g : E)
    (k : K) (m : P.coverM p) :
    P.inducedSmoothTranslateCompact p F g (k * ιM m) =
      σ m⁻¹ (P.inducedSmoothTranslateCompact p F g k) := by
  have h := F.property.2 (g⁻¹ * (k : E)) m 0 1
  change F.val (g⁻¹ * ((k : E) * (m : E))) = σ m⁻¹ (F.val (g⁻¹ * (k : E)))
  simpa only [P.coverA_zero p hp, Subgroup.coe_one, mul_one, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul, mul_assoc] using h

variable [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure (R.coverMaximalCompact p))
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] [IsHaarMeasure μ]

local notation "mass" => P.coverOppositePowerMass p hp hP μ
local notation "α" => fun (N : ℕ) (s : ℝ) =>
  ((mass N : ℝ) : ℂ)⁻¹ * (P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹

omit [CompleteSpace V] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace (P.CoverCompactQuotient p)] in
@[simp] theorem coverNormalizedSplitKernel_apply (F : P.inducedSmooth p σ ν) (w : V)
    (N : ℕ) (s : ℝ) (u : C(K, V)) (x : K) :
    P.coverNormalizedSplitKernel p hp hP μ F w N s u x =
      α N s • ∫ k : K, inner ℂ w (u (x * k⁻¹)) • P.inducedSmoothTranslateCompact p F (a s) k ∂μ := rfl

/-- The normalized split kernel is a bounded operator on continuous compact
sections, equipped with the supremum norm. -/
def coverNormalizedSplitKernelOperator [CompactSpace (R.coverMaximalCompact p)]
    (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ) : C(K, V) →L[ℂ] C(K, V) := by
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let q := P.inducedSmoothTranslateCompact p F (a s)
  let f (u : C(K, V)) (x k : K) := inner ℂ w (u (x * k⁻¹)) • q k
  have hint (u : C(K, V)) (x : K) : Integrable (f u x) μ :=
    ((continuous_const.inner (u.continuous.comp (continuous_const.mul continuous_inv))).smul
      q.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : C(K, V) →ₗ[ℂ] C(K, V) :=
    { toFun := P.coverNormalizedSplitKernel p hp hP μ F w N s
      map_add' := fun u v => by
        ext x
        simp only [ContinuousMap.add_apply, P.coverNormalizedSplitKernel_apply]
        change α N s • (∫ k, f (u + v) x k ∂μ) = α N s • (∫ k, f u x k ∂μ) + α N s • (∫ k, f v x k ∂μ)
        have h : f (u + v) x = fun k => f u x k + f v x k := by
          funext k
          simp only [f, ContinuousMap.add_apply, inner_add_right, add_smul]
        rw [h, integral_add (hint u x) (hint v x), smul_add]
      map_smul' := fun z u => by
        ext x
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, P.coverNormalizedSplitKernel_apply]
        change α N s • (∫ k, f (z • u) x k ∂μ) = z • (α N s • (∫ k, f u x k ∂μ))
        have h : f (z • u) x = fun k => z • f u x k := by
          funext k
          simp only [f, ContinuousMap.smul_apply, inner_smul_right, mul_smul]
        rw [h, integral_smul, smul_comm (α N s) z] }
  refine T.mkContinuous (‖α N s‖ * (‖w‖ * ‖q‖ * μ.real univ)) fun u => ?_
  have hC : 0 ≤ ‖α N s‖ * (‖w‖ * ‖q‖ * μ.real univ) * ‖u‖ := by positivity
  apply (ContinuousMap.norm_le _ hC).2
  intro x
  have hbound (k : K) : ‖f u x k‖ ≤ ‖w‖ * ‖u‖ * ‖q‖ := by
    dsimp only [f]
    rw [norm_smul]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)))
      (q.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  change ‖α N s • (∫ k, f u x k ∂μ)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖α N s‖ * (‖w‖ * ‖u‖ * ‖q‖ * μ.real univ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall hbound)) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace V] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace (P.CoverCompactQuotient p)] in
@[simp] theorem coverNormalizedSplitKernelOperator_apply [CompactSpace (R.coverMaximalCompact p)]
    (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ) (u : C(K, V)) :
    P.coverNormalizedSplitKernelOperator p hp hP μ F w N s u =
      P.coverNormalizedSplitKernel p hp hP μ F w N s u := rfl

omit [CompleteSpace V] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace (P.CoverCompactQuotient p)] in
/-- A left translate of the input gives the same left translate of the kernel value. -/
theorem coverNormalizedSplitKernel_comp_mul_left (F : P.inducedSmooth p σ ν) (w : V)
    (N : ℕ) (s : ℝ) (u : C(K, V)) (r x : K) :
    P.coverNormalizedSplitKernel p hp hP μ F w N s
      (u.comp ⟨fun k => r * k, continuous_const.mul continuous_id⟩) x =
      P.coverNormalizedSplitKernel p hp hP μ F w N s u (r * x) := by
  simp only [coverNormalizedSplitKernel_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_assoc]

omit [CompleteSpace V] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [BorelSpace (P.CoverCompactQuotient p)] in
/-- With inversion-invariant Haar measure, the kernel is the integrated
compact density applied to the split translate of the induced section. -/
theorem coverNormalizedSplitKernel_eq_integral_translates [Measure.IsInvInvariant μ]
    (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ) (u : C(K, V)) (x : K) :
    P.coverNormalizedSplitKernel p hp hP μ F w N s u x =
      α N s • ∫ r : K, inner ℂ w (u r) • P.inducedSmoothTranslateCompact p F ((r : E) * a s) x ∂μ := by
  rw [coverNormalizedSplitKernel_apply]
  let f (r : K) := inner ℂ w (u r) • P.inducedSmoothTranslateCompact p F ((r : E) * a s) x
  apply congrArg (fun z : V => α N s • z)
  calc
    _ = ∫ k : K, f (x * k⁻¹) ∂μ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [f, inducedSmoothTranslateCompact, ContinuousMap.coe_mk, mul_inv_rev,
        inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]
    _ = ∫ k : K, f (x * k) ∂μ := integral_inv_eq_self (fun k : K => f (x * k)) μ
    _ = _ := integral_mul_left_eq_self f x

omit [BorelSpace P.oppositePair.nilradicalLieSpace] [BorelSpace (P.CoverCompactQuotient p)] in
/-- The kernel values have right covariance for the compact Levi action. -/
theorem coverNormalizedSplitKernel_mul_coverM [Measure.IsMulRightInvariant μ]
    (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ) (u : C(K, V))
    (x : K) (m : P.coverM p) :
    P.coverNormalizedSplitKernel p hp hP μ F w N s u (x * ιM m) =
      σ m⁻¹ (P.coverNormalizedSplitKernel p hp hP μ F w N s u x) := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let q := P.inducedSmoothTranslateCompact p F (a s)
  let f (k : K) := inner ℂ w (u (x * k⁻¹)) • q k
  have hint : Integrable f μ :=
    ((continuous_const.inner (u.continuous.comp (continuous_const.mul continuous_inv))).smul
      q.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [coverNormalizedSplitKernel_apply, map_smul]
  rw [← (σ m⁻¹).integral_comp_comm hint]
  apply congrArg (fun z : V => α N s • z)
  let g (k : K) := inner ℂ w (u ((x * ιM m) * k⁻¹)) • q k
  change (∫ k, g k ∂μ) = ∫ k, σ m⁻¹ (f k) ∂μ
  rw [← integral_mul_right_eq_self g (ιM m)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have he : (x * ιM m) * (k * ιM m)⁻¹ = x * k⁻¹ := by group
  simp only [g, f, he, q, P.inducedSmoothTranslateCompact_mul_coverM p hp hP F (a s) k m,
    map_smul]

end Langlands.RealReductive.ParabolicPair
