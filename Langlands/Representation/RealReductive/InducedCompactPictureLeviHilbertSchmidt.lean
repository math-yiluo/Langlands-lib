import Langlands.Analysis.ContinuousOperatorKernelHilbertSchmidt
import Langlands.Representation.Archimedean.GardingKernelOperations
import Langlands.Representation.RealReductive.InducedCompactPictureLeviAction

/-! # Hilbert–Schmidt estimates from the inducing character -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.LinearLieGroup
open scoped CompactlySupported InnerProductSpace Manifold ContDiff Pointwise

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Langlands.RealReductive.ParabolicPair

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M" => P.zeroLeviSubgroup
local notation "M₀" => P.zeroLevi.zeroGroup
local notation "K" => R.maximalCompact
local notation "dk" => R.maximalCompactHaar

local instance : ChartedSpace P.zeroLevi.lieAlgebra M := P.zeroLevi.expChartedSpace
local instance : LieGroup 𝓘(ℝ, P.zeroLevi.lieAlgebra) ∞ M := P.zeroLevi.lieGroup ∞

variable [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μA : Measure P.splitPartSlice) (μN : Measure P.nilradicalSubgroup)
  [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μN]
  (ν : P.ComplexDual)

/-- A zero Levi test obtained by integrating a smooth ambient test in the
split and nilradical coordinates. -/
def inducedLeviGardingKernel {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ)
    (F : C_c(R.zeroGroup, ℂ)) (hF : ∀ g : R.zeroGroup, F g = f.val (g : G)) (k k' : K) :
    smoothCompactKernels P.zeroLevi.lieAlgebra M :=
  ⟨P.inducedLeviTest μA μN ν F k k',
    (P.zeroLevi.mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
      P.zeroLevi_lieSplitComponent_eq_bot).mp
      (P.inducedLeviTest_mem_testFunction μA μN ν F f hF k k' 1)⟩

private theorem exists_uniform_bound_inducedLeviTest (F : C_c(R.zeroGroup, ℂ)) :
    ∃ (U : Set M) (C : ℝ), IsCompact U ∧ 0 ≤ C ∧
      (∀ k k' m, ‖P.inducedLeviTest μA μN ν F k k' m‖ ≤ C) ∧
      (∀ k k' m, m ∉ U → P.inducedLeviTest μA μN ν F k k' m = 0) := by
  obtain ⟨U, hU, hsup⟩ := P.exists_compact_support_inducedLeviTest μA μN ν F
  have hK : IsCompact (univ : Set (K × K)) := isCompact_univ
  obtain ⟨C, hC⟩ := (hK.prod hU).exists_bound_of_continuousOn
    (P.continuous_inducedLeviTest_apply μA μN ν F).continuousOn
  have hzero (k k' : K) (m : M) (hm : m ∉ U) :
      P.inducedLeviTest μA μN ν F k k' m = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hm (hsup k k' h))
  refine ⟨U, max C 0, hU, le_max_right _ _, fun k k' m => ?_, hzero⟩
  by_cases hm : m ∈ U
  · exact (hC ((k, k'), m) ⟨mem_univ _, hm⟩).trans (le_max_left _ _)
  · simp [hzero k k' m hm]

variable [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  (μM : Measure P.zeroLevi.zeroGroup) [IsHaarMeasure μM] [IsInvInvariant μM]
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

omit [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  [IsHaarMeasure μM] in
private theorem map_zeroLeviHaar_isInvInvariant :
    IsInvInvariant (μM.map P.zeroLeviZeroGroupEquiv) := by
  let e := P.zeroLeviZeroGroupEquiv
  change IsInvInvariant (μM.map e)
  refine ⟨?_⟩
  have he : Inv.inv ∘ e = e ∘ Inv.inv := funext fun m => (map_inv e m).symm
  have hm : Measurable (e : M₀ → M) := e.continuous.measurable
  change (μM.map e).map Inv.inv = μM.map e
  rw [Measure.map_map measurable_inv hm, he, ← Measure.map_map hm measurable_inv]
  exact congrArg (Measure.map e) (map_inv_eq_self (μ := μM))

omit [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup] in
private theorem integrated_adjointGardingKernel
    (σ : Measure M) [IsHaarMeasure σ] [IsInvInvariant σ]
    (φ : smoothCompactKernels P.zeroLevi.lieAlgebra M) (hδ : δ.IsUnitary) :
    let w (a : smoothCompactKernels P.zeroLevi.lieAlgebra M) : C_c(M, ℂ) :=
      ⟨⟨a.val, a.property.1.continuous⟩, a.property.2⟩
    integratedCompactSupportAction δ.action δ.continuous_action σ (w (adjointGardingKernel φ)) =
      (integratedCompactSupportAction δ.action δ.continuous_action σ (w φ)).adjoint := by
  let := P.zeroLevi.t2Space
  let := P.zeroLevi.locallyCompactSpace
  ext1 a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_adjointGardingIntegral σ δ.action δ.continuous_action hδ φ a b

/-- A regular character bounds the squared Hilbert–Schmidt basis sums of all
adjoint Levi kernel entries formed from a single smooth test. -/
theorem exists_uniform_sqSum_inducedLeviKernel_adjoint
    (hδ : δ.IsUnitary) {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θ : M₀ → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θ)
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ)
    (F : C_c(R.zeroGroup, ℂ)) (hF : ∀ g : R.zeroGroup, F g = f.val (g : G))
    (s : Set δ.Space) (b : HilbertBasis s ℂ δ.Space) :
    ∃ D : ℝ, ∀ k k' (t : Finset s),
      ∑ i ∈ t, ‖(P.inducedLeviKernel μM μA μN δ ν F (k, k')).adjoint (b i)‖ ^ 2 ≤ D := by
  let := P.zeroLevi.t2Space
  let := P.zeroLevi.locallyCompactSpace
  let := P.zeroLevi.secondCountableTopology
  let e := P.zeroLeviZeroGroupEquiv
  let σ := μM.map e
  let : IsHaarMeasure σ := e.isHaarMeasure_map μM
  let : IsInvInvariant σ := P.map_zeroLeviHaar_isInvInvariant μM
  let e' := e.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e' μM σ := ⟨e'.measurable, rfl⟩
  let θ := Θ ∘ e.symm
  have hθ : LocallyIntegrable θ σ :=
    P.zeroLevi.locallyIntegrable_fullSliceCharacter P.zeroLevi_zeroGroup_eq_top
      P.zeroLevi_lieSplitComponent_eq_bot hΘ
  obtain ⟨U, C, hU, hC, hφbound, hφzero⟩ := P.exists_uniform_bound_inducedLeviTest μA μN ν F
  let V := U * U⁻¹
  have hV : IsCompact V := hU.mul hU.inv
  have hθV : IntegrableOn (fun m => ‖θ m‖) V σ := (hθ.integrableOn_isCompact hV).norm
  let D := C ^ 2 * σ.real U
  refine ⟨D * ∫ m in V, ‖θ m‖ ∂σ, fun k k' t => ?_⟩
  let φ := P.inducedLeviGardingKernel μA μN ν f F hF k k'
  let ψ := gardingKernelConvolution σ φ (adjointGardingKernel φ)
  have hφ0 (a : M) (ha : a ∉ U) : φ.val a = 0 := hφzero k k' a ha
  have hφC (a : M) : ‖φ.val a‖ ≤ C := hφbound k k' a
  have hψ0 (x : M) (hx : x ∉ V) : ψ.val x = 0 := by
    rw [gardingKernelConvolution_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
    change φ.val a * star (φ.val ((a⁻¹ * x)⁻¹)) = 0
    by_cases ha : a ∈ U
    · have hax : (a⁻¹ * x)⁻¹ ∉ U := by
        intro hax
        exact hx (Set.mem_mul.mpr ⟨a, ha, a⁻¹ * x, hax, by simp⟩)
      rw [hφ0 _ hax, star_zero, mul_zero]
    · rw [hφ0 _ ha, zero_mul]
  have hψD (x : M) : ‖ψ.val x‖ ≤ D := by
    rw [gardingKernelConvolution_apply]
    have hzero (a : M) (ha : a ∉ U) : φ.val a * (adjointGardingKernel φ).val (a⁻¹ * x) = 0 := by
      rw [hφ0 a ha, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply norm_setIntegral_le_of_norm_le_const hU.measure_lt_top
    intro a _
    change ‖φ.val a * star (φ.val ((a⁻¹ * x)⁻¹))‖ ≤ C ^ 2
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hφC _) (hφC _) (norm_nonneg _) hC
  have hψ : ψ.val ∈ TestFunction P.zeroLevi χM :=
    (P.zeroLevi.mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
      P.zeroLevi_lieSplitComponent_eq_bot).mpr ψ.property
  obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 ψ.val hψ
  let w (a : smoothCompactKernels P.zeroLevi.lieAlgebra M) : C_c(M, ℂ) :=
    ⟨⟨a.val, a.property.1.continuous⟩, a.property.2⟩
  let J := integratedCompactSupportAction δ.action δ.continuous_action σ
  let B := P.inducedLeviKernel μM μA μN δ ν F (k, k')
  have hB : J (w φ) = B := by
    ext1 a
    rw [P.inducedLeviKernel_apply]
    change (∫ m : M, φ.val m • δ.action m a ∂σ) = _
    rw [← he.integral_comp']
    rfl
  have hT' : T = J (w ψ) := by
    ext1 a
    rw [(hI a).2]
    change _ = ∫ m : M, ψ.val m • δ.action m a ∂σ
    rw [← he.integral_comp']
    rfl
  have hψop : J (w ψ) = B.comp B.adjoint := by
    rw [integratedCompactSupportAction_convolution δ.action δ.continuous_action σ
      (w φ) (w (adjointGardingKernel φ)) (w ψ) (fun _ => rfl),
      P.integrated_adjointGardingKernel δ σ φ hδ, hB]
  have htrace : operatorTrace (B.comp B.adjoint) = ∫ m : M, ψ.val m * θ m ∂σ := by
    rw [← hψop, ← hT', htr, ← he.integral_comp']
    apply integral_congr_ae
    filter_upwards with m
    simp only [θ, Function.comp_apply, show e.symm (e' m) = m from e.symm_apply_apply m]
    rfl
  have hpair : Integrable (fun m : M => ψ.val m * θ m) σ := by
    apply e'.measurableEmbedding.integrable_map_iff.mpr
    change Integrable (fun m : M₀ => ψ.val (e m) * Θ (e.symm (e m))) μM
    simp only [e.symm_apply_apply]
    simpa only [e, zeroLeviZeroGroupEquiv_apply] using hΘ.2.1 ψ.val hψ
  have htrace_bound : ‖operatorTrace (B.comp B.adjoint)‖ ≤ D * ∫ m in V, ‖θ m‖ ∂σ := by
    rw [htrace, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun m hm => by rw [hψ0 m hm, zero_mul])]
    calc
      _ ≤ ∫ m in V, ‖ψ.val m * θ m‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ m in V, D * ‖θ m‖ ∂σ := by
        refine integral_mono hpair.norm.integrableOn (hθV.const_mul D) fun m => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hψD m) (norm_nonneg _)
      _ = _ := integral_const_mul D _
  have htraceClass : IsTraceClass (B.comp B.adjoint) := (hT'.trans hψop) ▸ hT
  have ht := operatorTraceBasis δ.Space _ s b htraceClass
  have hdiag (i : s) : ‖⟪b i, (B.comp B.adjoint) (b i)⟫_ℂ‖ = ‖B.adjoint (b i)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_adjoint B,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
      inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  have hsum : Summable (fun i => ‖B.adjoint (b i)‖ ^ 2) := by
    simpa only [hdiag] using ht.1
  have htotal := traceIn_adjoint_comp_re B.adjoint b
  rw [ContinuousLinearMap.adjoint_adjoint, ← ht.2] at htotal
  calc
    _ ≤ ∑' i, ‖B.adjoint (b i)‖ ^ 2 := hsum.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ = (operatorTrace (B.comp B.adjoint)).re := htotal.symm
    _ ≤ ‖operatorTrace (B.comp B.adjoint)‖ := Complex.re_le_norm _
    _ ≤ _ := htrace_bound

/-- The integrated Levi kernel of a smooth test acts by a Hilbert–Schmidt
operator on the full compact-picture space. -/
theorem isHilbertSchmidt_inducedLeviKernelOperator
    (hδ : δ.IsUnitary) {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θ : M₀ → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θ)
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ)
    (F : C_c(R.zeroGroup, ℂ)) (hF : ∀ g : R.zeroGroup, F g = f.val (g : G)) :
    IsHilbertSchmidt (P.inducedLeviKernelOperator δ ν μM μA μN F) := by
  let := R.secondCountableTopology
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ δ.Space
  obtain ⟨D, hD⟩ :=
    P.exists_uniform_sqSum_inducedLeviKernel_adjoint μA μN ν μM δ hδ hΘ f F hF s b
  exact isHilbertSchmidt_continuousOperatorKernel dk
    (P.inducedLeviKernel μM μA μN δ ν F) s b D hD

end Langlands.RealReductive.ParabolicPair
