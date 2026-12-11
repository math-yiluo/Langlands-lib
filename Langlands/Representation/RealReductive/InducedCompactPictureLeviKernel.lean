import Langlands.Representation.RealReductive.InducedCompactPictureLeviTest
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction

/-! # The integrated zero Levi kernel -/

noncomputable section

open Filter Function Langlands.Archimedean Langlands.Analysis.OperatorIdeals MeasureTheory
  MeasureTheory.Measure Set
open scoped CompactlySupported Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem continuous_zeroLeviSliceAction
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    IsContinuousRepresentation (δ.action.comp P.zeroLevi.zeroGroup.subtype) :=
  δ.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

variable [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
  (μN : Measure P.nilradicalSubgroup)
  [IsFiniteMeasureOnCompacts μM] [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μN]

local notation "M₀" => P.zeroLevi.zeroGroup
local notation "K" => R.maximalCompact
local notation "eM" => P.zeroLeviZeroGroupEquiv

private def inducedLeviSliceTest (ν : P.ComplexDual) (f : C_c(R.zeroGroup, ℂ))
    (q : K × K) : C_c(M₀, ℂ) :=
  (P.inducedLeviTest μA μN ν f q.1 q.2).comp (eM).toHomeomorph.toCocompactMap

omit [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup] in
private theorem continuous_inducedLeviSliceTest (ν : P.ComplexDual) (f : C_c(R.zeroGroup, ℂ)) :
    Continuous (fun p : (K × K) × M₀ => P.inducedLeviSliceTest μA μN ν f p.1 p.2) := by
  have h : Continuous (fun p : (K × K) × M₀ => (p.1, eM p.2)) :=
    continuous_fst.prodMk ((eM).continuous.comp continuous_snd)
  exact (P.continuous_inducedLeviTest_apply μA μN ν f).comp' h

omit [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup] in
private theorem exists_compact_support_inducedLeviSliceTest (ν : P.ComplexDual)
    (f : C_c(R.zeroGroup, ℂ)) :
    ∃ U : Set M₀, IsCompact U ∧ ∀ q : K × K,
      tsupport (P.inducedLeviSliceTest μA μN ν f q) ⊆ U := by
  obtain ⟨U, hU, h⟩ := P.exists_compact_support_inducedLeviTest μA μN ν f
  refine ⟨eM ⁻¹' U, (eM).toHomeomorph.isCompact_preimage.mpr hU, fun q => ?_⟩
  change tsupport ((P.inducedLeviTest μA μN ν f q.1 q.2 : P.zeroLeviSubgroup → ℂ) ∘
    (eM).toHomeomorph) ⊆ eM ⁻¹' U
  rw [tsupport_comp_eq_preimage]
  exact preimage_mono (h q.1 q.2)

variable (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

private theorem continuous_inducedLeviKernel (ν : P.ComplexDual) (f : C_c(R.zeroGroup, ℂ)) :
    Continuous (fun q : K × K =>
      integratedCompactSupportAction (δ.action.comp P.zeroLevi.zeroGroup.subtype)
        (P.continuous_zeroLeviSliceAction δ) μM (P.inducedLeviSliceTest μA μN ν f q)) := by
  let := R.secondCountableTopology
  let := P.zeroLevi.secondCountableTopology_zeroGroup
  let := P.zeroLevi.t2Space
  let φ := P.inducedLeviSliceTest μA μN ν f
  let π := δ.action.comp P.zeroLevi.zeroGroup.subtype
  let hπ := P.continuous_zeroLeviSliceAction δ
  let Aφ := integratedCompactSupportAction π hπ μM
  change Continuous (fun q : K × K => Aφ (φ q))
  obtain ⟨U, hU, hφ⟩ := P.exists_compact_support_inducedLeviSliceTest μA μN ν f
  obtain ⟨C, hC, hπC⟩ := exists_nonneg_opNorm_bound_on_compact π hπ hU
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let d (q : K × K) := (∫ m : M₀, ‖φ q m - φ q₀ m‖ ∂μM) * C
  have hzero (q : K × K) {m : M₀} (hm : m ∉ U) : φ q m = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hm (hφ q h))
  have hcont : Continuous d := by
    have hF : Continuous (fun p : (K × K) × M₀ => φ p.1 p.2) :=
      P.continuous_inducedLeviSliceTest μA μN ν f
    have hF₀ : Continuous (fun p : (K × K) × M₀ => φ q₀ p.2) :=
      (φ q₀).continuous.comp continuous_snd
    have hdcont : Continuous (fun q : K × K => ∫ m : M₀, ‖φ q m - φ q₀ m‖ ∂μM) := by
      apply continuousOn_univ.mp
      refine continuousOn_integral_of_compact_support (μ := μM) hU
        (hF.sub hF₀).norm.continuousOn ?_
      intro q m _ hm
      simp only [hzero q hm, hzero q₀ hm, sub_self, norm_zero]
    exact hdcont.mul continuous_const
  have hd : Tendsto d (𝓝 q₀) (𝓝 0) := by
    have h : d q₀ = 0 := by simp only [d, sub_self, norm_zero, integral_zero, zero_mul]
    rw [← h]
    exact hcont.tendsto q₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) hd
  rw [← map_sub]
  have hsupport : tsupport (φ q - φ q₀) ⊆ U := by
    apply closure_minimal _ hU.isClosed
    intro m hm
    by_contra hmU
    exact hm (by
      change φ q m - φ q₀ m = 0
      simp only [hzero q hmU, hzero q₀ hmU, sub_self])
  exact norm_integratedCompactSupportAction_le π hπ μM _ hsupport hC hπC

/-- The compact-picture kernel obtained by applying the integrated inducing
representation to each zero Levi test. -/
def inducedLeviKernel (ν : P.ComplexDual) (f : C_c(R.zeroGroup, ℂ)) :
    C(K × K, δ.Space →L[ℂ] δ.Space) :=
  ⟨_, P.continuous_inducedLeviKernel μM μA μN δ ν f⟩

theorem inducedLeviKernel_apply (ν : P.ComplexDual) (f : C_c(R.zeroGroup, ℂ))
    (k k' : K) (x : δ.Space) :
    P.inducedLeviKernel μM μA μN δ ν f (k, k') x =
      ∫ m : M₀, P.inducedLeviTest μA μN ν f k k' (eM m) • δ.action m x ∂μM :=
  rfl

/-- A regular character of the inducing representation computes the trace of
each kernel entry formed from a smooth ambient test. -/
theorem inducedLeviKernel_isTraceClass_and_trace (ν : P.ComplexDual)
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θ : M₀ → ℂ}
    (hΘ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θ)
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) (F : C_c(R.zeroGroup, ℂ))
    (hF : ∀ g : R.zeroGroup, F g = f.val (g : G)) (k k' : K) :
    IsTraceClass (P.inducedLeviKernel μM μA μN δ ν F (k, k')) ∧
      operatorTrace (P.inducedLeviKernel μM μA μN δ ν F (k, k')) =
        ∫ m : M₀, P.inducedLeviTest μA μN ν F k k' (eM m) * Θ m ∂μM := by
  let φ := P.inducedLeviTest μA μN ν F k k'
  have hφ := P.inducedLeviTest_mem_testFunction μA μN ν F f hF k k' χM
  obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 (φ : P.zeroLeviSubgroup → ℂ) hφ
  have he : T = P.inducedLeviKernel μM μA μN δ ν F (k, k') := by
    apply ContinuousLinearMap.ext
    intro x
    rw [P.inducedLeviKernel_apply]
    exact (hI x).2
  rw [← he]
  exact ⟨hT, htr⟩

end Langlands.RealReductive.ParabolicPair
