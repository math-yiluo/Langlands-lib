import Langlands.Analysis.ContinuousOperatorKernelTrace
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.InducedCompactPictureLeviDiagonal
import Langlands.Representation.RealReductive.InducedCompactPictureLeviTraceClass
import Langlands.Representation.RealReductive.LeviInnerType

/-! # The induced character formula in distribution form -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.LinearLieGroup
  MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.RealReductive

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Irreducibility makes the continuous orbit of a nonzero vector cyclic. -/
private theorem exists_countable_inducingBasis {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hδ : P.IsBasicData δ ν) :
    ∃ (s : Set δ.Space), Countable s ∧ Nonempty (HilbertBasis s ℂ δ.Space) := by
  let := R.secondCountableTopology
  let : SecondCountableTopology P.zeroLeviSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.zeroLeviSubgroup : Set G)
  let : Nontrivial δ.Space := hδ.isIrreducible.1
  obtain ⟨x, hx⟩ := exists_ne (0 : δ.Space)
  let orbit : P.zeroLeviSubgroup → δ.Space := fun m => δ.action m x
  let W := Submodule.span ℂ (Set.range orbit)
  have hOrbit : Continuous orbit :=
    δ.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hxW : x ∈ W := Submodule.subset_span ⟨1, by simp [orbit]⟩
  have hW : W ≠ ⊥ := by
    intro h
    rw [h] at hxW
    exact hx (by simpa using hxW)
  have hInvariant (g : P.zeroLeviSubgroup) : ∀ y ∈ W, δ.action g y ∈ W := by
    change W ≤ W.comap (δ.action g).toLinearMap
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    change (δ.action g * δ.action m) x ∈ W
    rw [← map_mul]
    exact Submodule.subset_span ⟨g * m, rfl⟩
  have hDense := FormalAdjointCommutant.dense_of_invariant δ.action hδ.isIrreducible W hInvariant hW
  let : SeparableSpace δ.Space := hDense.isSeparable_iff.mp (isSeparable_range hOrbit).span
  obtain ⟨s, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := δ.Space)
  have hSep : Pairwise fun i j : s => Disjoint (Metric.ball (b i) (1 / 2))
      (Metric.ball (b j) (1 / 2)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hSq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    by_contra! hlt
    have hBound := mul_nonneg (norm_nonneg (b i - b j))
      (show 0 ≤ 1 - ‖b i - b j‖ by linarith)
    nlinarith
  exact ⟨s, Pairwise.countable_of_isOpen_disjoint hSep (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num)), ⟨b⟩⟩

/-- The trace of the integrated normalized induction is represented on the zero group
by the induced class function of the inducing regular character. -/
theorem inducedCharacterDistribution (R : RealReductiveGroup A G) :
    InducedCharacterDistributionStatement.{u, v, w} R := by
  intro hR P δ ν hδ μM hμM χM Θδ hΘ χ _ μ hμ f hf
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let hI := connectedRealPointsInnerType A G R hR
  have hMI := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  let : IsInvInvariant μM := P.zeroLevi.isInvInvariant_zeroGroup_haar hMI μM
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  let : MeasurableSpace P.splitPartSlice := borel _
  let : BorelSpace P.splitPartSlice := ⟨rfl⟩
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  let := P.locallyCompactSpace_splitPartSlice
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let μA : Measure P.splitPartSlice := haar
  let μN : Measure P.nilradicalSubgroup := haar
  let fχ : TestFunction R χ := ⟨f, hf⟩
  let φ := globalTestFunction_restrictToZeroGroup hI fχ
  let F := globalTestWeight (R.zeroReductive hI) φ
  obtain ⟨c, _, hMap, hTrace⟩ :=
    P.exists_pos_map_and_trace_inducedLeviKernelOperator δ ν μM μA μN μ hI hδ.isUnitary hΘ
  obtain ⟨hT, hB, htr⟩ := hTrace φ
  obtain ⟨s, hs, ⟨d⟩⟩ := exists_countable_inducingBasis hδ
  let : Countable s := hs
  let B := P.inducedLeviKernel μM μA μN δ ν F
  have hEntry (k : R.maximalCompact) :=
    P.inducedLeviKernel_isTraceClass_and_trace μM μA μN δ ν hΘ fχ F (fun _ => rfl) k k
  obtain ⟨_, hDiag⟩ := continuousOperatorKernel_trace R.maximalCompactHaar B d hB
    (fun k => (hEntry k).1)
  have hDiag' := integral_congr_ae (μ := R.maximalCompactHaar)
    (Filter.Eventually.of_forall fun k => (hEntry k).2)
  have hCoord := P.integral_leviSliceCharacterIntegrand_eq_diagonal hR Θδ ν F μM μA μN
    (P.locallyIntegrable_zeroLeviCharacter Θδ hΘ)
  obtain ⟨hInt, hFormula⟩ := P.integrable_inducedCharacter_mul hR ν μ μM μA μN hΘ c hMap F
  have hTf :
      integratedOperator (P.normalizedInduction δ ν) μ fχ =
        P.compactSupportInductionAction δ ν μ F :=
    ContinuousLinearMap.ext fun _ => rfl
  refine ⟨hInt, (hasTraceOn_iff_integratedOperator (P.normalizedInduction δ ν) μ fχ _).2
    ⟨hTf.symm ▸ hT, ?_⟩⟩
  have hKernelTrace := hDiag.trans (hDiag'.trans hCoord.symm)
  have hActionTrace := htr.trans (congrArg (fun z : ℂ => ((c : ℝ) : ℂ) * z) hKernelTrace)
  exact (congrArg (fun T => operatorTrace T) hTf).trans (hActionTrace.trans hFormula.symm)

end Langlands.RealReductive
