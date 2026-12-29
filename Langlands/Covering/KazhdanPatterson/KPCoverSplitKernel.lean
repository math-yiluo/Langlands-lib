import Langlands.Covering.KazhdanPatterson.KPProjectedTrace
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSplit
import Langlands.Covering.KazhdanPatterson.KPJointSplitOperator
import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient

/-! # Integrating out the split centre in a projected covering trace -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Z" => (D).cocycle.Extension
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "I" => kpTraceCoverIntegral D C.levels C.proj C.rationalLift
open Filter Langlands.QuotientIntegration RankTwoMoments Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal _root_.Topology
local notation "M" => Z ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "X" => LeftQuotient Γ
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj
  (Nat.succ_ne_zero r) (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D C.rationalLift
  hLift C.levels C.proj (Nat.succ_ne_zero r)
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  (μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)) [μ.IsHaarMeasure]

/-- Average over the split centre with the degree normalization. -/
def coverSplitKernel (k : C_c(Z, ℂ)) : C_c(M, ℂ) :=
  let h := kpTraceNormalizedSplit_test d α n k.continuous k.hasCompactSupport
  ⟨⟨kpTraceNormalizedSplit d α n k, h.1⟩, h.2⟩

/-- The split Haar conversion factor divided by the degree of the cover. -/
def coverSplitScale : ℂ :=
  ((Measure.haarScalarFactor ((α.prod μ).map (d).symm) (coverHaarMeasure cov) : ℝ) : ℂ) * (n : ℂ)⁻¹

theorem coverSplitScale_ne_zero : C.coverSplitScale α μ ≠ 0 := by
  have := (d).symm.isHaarMeasure_map (α.prod μ)
  have hs := Measure.haarScalarFactor_pos_of_isHaarMeasure ((α.prod μ).map (d).symm) (coverHaarMeasure cov)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by exact_mod_cast hs.ne'))
    (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))

omit [MeasurableSpace M] [BorelSpace M] in
theorem coverSplitKernel.antiGenuine [α.IsMulRightInvariant] (k : C_c(Z, ℂ))
    (hk : kpTraceAntiGenuine (inl (D).cocycle) C.ε k) :
    kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (C.coverSplitKernel α k) := by
  obtain ⟨j,_,_,hj⟩ := kpTraceCoverSplit_average D C.levels C.proj (Nat.succ_ne_zero r)
    (fun b => Subtype.ext b.property) α n k
  change kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (kpTraceNormalizedSplit d α n k)
  intro a m
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
  rw [MonoidHom.comp_apply, ← map_mul, hj, hj, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc, Subgroup.mem_center_iff.mp ((D).cocycle.inl_mem_center a) (j t), mul_assoc, hk a]
  exact mul_left_comm _ _ _

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpSplitCentreQuotientAction D ν hν

theorem coverSplitKernel.integral (k : C_c(Z, ℂ)) (x : H) :
    C.coverSplitScale α μ • I hν k x = ∫ y, C.coverSplitKernel α k y • R y x ∂μ := by
  have hn (m : M) (y : H) : ‖R m y‖ = ‖y‖ := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
    exact (kpL2RightTranslate ν hν g).norm_map y
  have hc (y : H) : Continuous fun m => R m y := by
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact continuous_kpL2RightAction_orbit hν hLift C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) y
  refine Eq.trans ?_ (kpTraceSplitOperator.full d α n μ R hn hc (coverHaarMeasure cov)
    k.continuous k.hasCompactSupport x).symm
  rw [coverSplitScale, mul_smul, NNReal.smul_def, Complex.coe_smul]
  simp only [kpTraceCoverSplit_apply]
  rfl

variable {C hν μ}
namespace CoverPeriodModel
variable (A : C.CoverPeriodModel hν μ)
local notation "ρ" => A.volume
local notation "U" => A.unitary.symm

omit [μ.IsHaarMeasure] in
/-- The compatible quotient measure is finite for every two-sided Haar
measure when the automorphic measure is finite and nonzero. -/
theorem volume_finite [μ.IsMulRightInvariant] (hne : ν ≠ 0) : IsFiniteMeasure ρ := by
  let : BorelSpace (KPAutomorphicQuotient D C.rationalLift) := ⟨rfl⟩
  let e := (kpSplitCentreAutomorphicHomeomorph D C.rationalLift C.levels).toMeasurableEquiv
  have he (z : Z) (a : Q) :
      rightTranslate Γ (q z) (e a) = e (LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D C.rationalLift) z a) := by
    obtain ⟨y,rfl⟩ := LeftCosetSpace.mk_surjective (kpAutomorphicSubgroup D C.rationalLift) a
    change LeftCosetSpace.mk Γ (q y * q z) = LeftCosetSpace.mk Γ (q (y*z))
    rw [map_mul]
  have hi (g : M) : MeasurePreserving (rightTranslate Γ g) (ν.map e) (ν.map e) := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    refine ⟨(rightTranslate Γ (q z)).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate Γ (q z)).measurable e.measurable,
      show rightTranslate Γ (q z) ∘ e = e ∘ LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D C.rationalLift) z
        from funext (he z), ← Measure.map_map e.measurable (hν z).measurable, (hν z).map_eq]
  have hΓ : IsClosed (Γ : Set M) := Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_t2Space Γ hΓ
  let := leftQuotient_locallyCompactSpace Γ
  let : SecondCountableTopology X := TopologicalSpace.Quotient.secondCountableTopology
    (leftQuotient_isOpenQuotientMap Γ).isOpenMap
  let : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology (Γ : Set M)
  let : (Measure.count : Measure Γ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  let := A.compatible.regular
  obtain ⟨a,_,ha⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Γ hΓ Measure.count
    ρ (ν.map e) A.compatible.nonzero ((Measure.map_eq_zero_iff e.measurable.aemeasurable).not.mpr hne)
    A.compatible.right_invariant hi
  rw [ha]
  exact (ν.map e).smul_finite ENNReal.ofReal_ne_top

variable {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {a : ℂ}
local notation "w" => C.coverSplitScale α μ / a

theorem split_convolution (k : C_c(Z, ℂ)) (ha : a ≠ 0) (hT : ∀ x, T x = a • I hν k x) :
    isometryConj U ((w) • T) = kpQuotientConvolution Γ μ ρ A.compatible (C.coverSplitKernel α k) := by
  apply A.convolution
  intro x
  rw [_root_.smul_apply, hT, smul_smul, div_mul_cancel₀ _ ha]
  exact coverSplitKernel.integral C α μ hν k x

/-- Recover the projected trace without a trace-class hypothesis on the full integral. -/
theorem split_period_limit (k : C_c(Z, ℂ)) [IsFiniteMeasure A.volume] {P : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace P]
    {z : ℂ} (hp : IsKPProjectedTrace T P 1 z) (ha : a ≠ 0) (hT : ∀ x, T x = a • I hν k x)
    (b : PeriodCells (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))
    {B : ℝ → Set X} (hm : ∀ i, MeasurableSet (B i)) (hk : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ρ (B i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => (∫ x in B i, twistedKernelDiagonal Γ (MonoidHom.id M) (fun _ y => y) (C.coverSplitKernel α k) x ∂ρ) -
      ∫ x in B i, b.diagonal («μ» := ρ) (isometryConj U (((w) • T) ∘L Pᗮ.starProjection)) x ∂ρ)
      atTop (𝓝 ((w) * z)) := by
  have h := (hp.smul (w)).period_limit («Γ» := Γ) («μ» := μ) («ν» := ρ) (hν := A.compatible)
    (f := C.coverSplitKernel α k) U (split_convolution α A k ha hT) b hm hk ho
  simpa only [one_mul] using h

end CoverPeriodModel
end KPTraceCoverData
end Langlands.KazhdanPatterson
