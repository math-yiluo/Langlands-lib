import Langlands.HarmonicAnalysis.Distribution.DominatedQuadraticCutoff
import Langlands.Representation.Archimedean.NilpotentRaisedDefect
import Langlands.Representation.Archimedean.RealAdjointDistributionUniqueness
import Langlands.Representation.Archimedean.RealAdjointRegularInvariance

/-! # Extension of invariant eigendistributions from the regular locus -/

noncomputable section

open LieAlgebra Module MeasureTheory Polynomial Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

universe u v

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

section Nilpotent

attribute [local instance] LieRing.ofAssociativeRing
variable {A : Opens L}
local notation "S" => derivedSeries ℝ L 1
local notation "Distr" => 𝓓'(A, ℂ)
local notation "AdjInv" => IsInvariantUnderLinearFields (A := A) continuousRealLieAdjoint
local notation "X[" z "]" => linearFieldDistributionAction (Ω := A) (continuousRealLieAdjoint z)
local notation "P" => realLieDerivedEulerField (L := L)

set_option maxHeartbeats 850000 in
/-- Agreement outside the adjoint nilpotent set suffices when the second distribution
has dominated test convergence. -/
theorem eq_of_dominated_of_dsupport_sub_nilpotent
    [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]
    [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    [MeasurableSpace L] [BorelSpace L] {μ : Measure L} [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (hBS : B.IsSymm)
    (hBI : B.lieInvariant L) (b : Basis ι ℝ L) (D : Distr) (hD : AdjInv D)
    (z : ℂ) (heig : bilinFormLaplacianDistributionAction B hB b D = z • D)
    (W : Distr) (hv : HasDominatedTestConvergence μ W) (hinv : AdjInv W)
    (hN : ∀ x ∈ Distribution.dsupport (D - W) ∩ (A : Set L),
      IsNilpotent (LieAlgebra.ad ℝ L x)) : D = W := by
  let U := D - W
  let Q := bilinFormLaplacianDistributionAction (Ω := A) B hB b
  have hU : AdjInv U := by
    intro x
    change X[x] (D - W) = 0
    rw [map_sub, show X[x] D = 0 from hD x, show X[x] W = 0 from hinv x, sub_zero]
  have he : Q W - z • W = z • U - Q U := by
    unfold U
    rw [map_sub, smul_sub, show Q D = z • D from heig]
    abel
  have hvan : Distribution.IsVanishingOn U {x | derivedQuadraticLevel B x ≠ 0} := by
    intro f hf
    apply smoothDistribution_isVanishingOn_compl_dsupport U
    intro x hx hxD
    exact hf hx (derivedQuadraticLevel_eq_zero_of_nilpotent B hBS hBI
      (hN x ⟨hxD, f.tsupport_subset hx⟩))
  have hdef : Distribution.IsVanishingOn (Q W - z • W) {x | derivedQuadraticLevel B x ≠ 0} := by
    obtain ⟨_, F, C, hsplit, _, _, _, _, _, hpres⟩ :=
      exists_reductiveQuadraticDistributionSplit (A := A) B hB hBS hBI b
    rw [he, show Q = F + C from hsplit]
    intro f hf
    change z • U f - (F U f + C U f) = 0
    rw [hvan f hf, (hpres U _ hvan).2.1 f hf, (hpres U _ hvan).2.2.2 f hf, smul_zero,
      add_zero, sub_zero]
  have hr : quadraticLevelRaising B P (Q W - z • W) = 0 :=
    HasDominatedTestConvergence.raising_defect_eq_zero B P (symm_realLieDerivedEulerField B hBS hBI)
      realLieDerivedEulerField_idempotent hB hBS b hv (ae_derivedQuadraticLevel_ne_zero B hBS hBI hB μ)
      z hdef
  apply sub_eq_zero.mp
  apply realNilpotentDistribution_eq_zero_of_raisedQuadraticDefect B hB hBS hBI b U hU hN z
  change quadraticLevelRaising B P (Q U - z • U) = 0
  rw [← neg_sub, ← he, map_neg, hr, neg_zero]

end Nilpotent

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {A A₀ : Opens X}

private theorem invariant_restrict (hA₀ : A₀ ≤ A)
    {Y : Type*} {ρ : Y → X →L[ℝ] X} {T : 𝓓'(A, ℂ)}
    (hT : IsInvariantUnderLinearFields ρ T) :
    IsInvariantUnderLinearFields ρ (restrictOpenDistribution hA₀ T) := by
  intro y
  apply DFunLike.ext
  intro f
  let j : 𝓓(A₀, ℝ) →L[ℝ] 𝓓(A, ℝ) := TestFunction.monoCLM ℝ
  let D₀ := vectorFieldDivergenceTest (Ω := A₀) (ρ y).contDiff.contDiffOn
  let D := vectorFieldDivergenceTest (Ω := A) (ρ y).contDiff.contDiffOn
  have hj (g : 𝓓(A₀, ℝ)) : ((j g : 𝓓(A, ℝ)) : X → ℝ) = g := by simp [j, hA₀]
  have hcomm : j (D₀ f) = D (j f) := by
    ext x
    rw [congrFun (hj _) x]
    simp only [D₀, D, vectorFieldDivergenceTest_apply, hj]
  change T (j (D₀ f)) = 0
  rw [hcomm]
  exact DFunLike.congr_fun (hT y) (j f)

variable {s : L}
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

private theorem inclusion_adjoint (y w : Z) :
    realAdjointCentralizerInclusion s (continuousRealLieAdjoint y w) =
      ⁅(y : L), s + realAdjointCentralizerInclusion s w⁆ := by
  have hys : ⁅(y : L), s⁆ = 0 := by
    rw [← lie_skew, (mem_adjointCentralizer_iff s (y : L)).mp y.2, neg_zero]
  change ⁅(y : L), (w : L)⁆ = ⁅(y : L), s + (w : L)⁆
  rw [lie_add, hys, zero_add]

private theorem finiteSpace_instances (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LocallyCompactSpace E ∧ SecondCountableTopology E ∧
      IsTopologicalAddGroup E ∧ T2Space E :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Helpers

/-- Compare an invariant quadratic eigendistribution with a second invariant
distribution satisfying dominated test convergence for additive Haar measure. -/
def RealAdjointDominatedExtension (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] : Prop :=
  radical ℝ L = center ℝ L →
  ∀ [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure],
  ∀ (B : LinearMap.BilinForm ℝ L), B.lieInvariant L →
    ∀ (hnd : B.Nondegenerate), B.IsSymm → ∀ (A : Opens L) (T W : 𝓓'(A, ℂ)) (c : ℂ),
    IsInvariantUnderLinearFields continuousRealLieAdjoint T →
    IsInvariantUnderLinearFields continuousRealLieAdjoint W →
    HasDominatedTestConvergence μ W →
    Distribution.IsVanishingOn (T - W) (realAdjointRegularSet L) →
    bilinFormLaplacianDistributionAction B hnd (Module.finBasis ℝ L) T = c • T → T = W

set_option maxHeartbeats 4200000 in
/-- The extension principle holds by descent to centralizers followed by the
nilpotent support argument. -/
theorem realAdjointDominatedExtension :
    RealAdjointDominatedExtension L := by
  classical
  suffices h : ∀ n : ℕ, ∀ (M : Type u) [LieRing M] [LieAlgebra ℝ M]
      [FiniteDimensional ℝ M], finrank ℝ M = n → RealAdjointDominatedExtension M from
    h _ L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hdim hr _ _ μ _ B hB hnd hSymm A T W c hT hW hw hreg heig
    by_cases hnon : Nontrivial (derivedSeries ℝ M 1)
    · let : Nontrivial (derivedSeries ℝ M 1) := hnon
      let : IsKilling ℝ (derivedSeries ℝ M 1) := isKilling_derived_of_radical_eq_center hr
      let : IsKilling ℝ (M ⧸ center ℝ M) := isKilling_centerQuotient hr
      apply eq_of_dominated_of_dsupport_sub_nilpotent B hnd hSymm hB
        (Module.finBasis ℝ M) T hT c heig W hw hW
      intro x hx
      by_contra hn
      let s : M := adjointJordanSemisimpleElement (K := ℝ) x
      let Z := adjointCentralizer (K := ℝ) s
      let d := finrank ℝ (ad ℝ M s).range
      let : NormedAddCommGroup Z := realLieAlgebraNorm Z
      let : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
      let : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
      let : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
      let : TopologicalSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace
      let : MeasurableSpace Z := borel Z
      obtain ⟨hlc, hsc, hadd, ht2⟩ := finiteSpace_instances Z
      let : BorelSpace Z := ⟨rfl⟩
      let s₀ : Z := ⟨s, lie_self s⟩
      let z : Z := adjointJordanCentralizerPoint (K := ℝ) x - s₀
      have hsz : s₀ + z = adjointJordanCentralizerPoint (K := ℝ) x := by simp [z]
      have hxs : s + realAdjointCentralizerInclusion s z = x := congrArg Subtype.val hsz
      have hs := isSemisimple_ad_adjointJordanSemisimpleElement (K := ℝ) x
      have hz : IsUnit (adjointCentralizerTransverseAction (K := ℝ) s (s₀ + z)) := by
        rw [hsz]
        exact isUnit_adjointCentralizerTransverseAction_jordan x
      have hlt : finrank ℝ Z < n := hdim ▸ finrank_adjointCentralizer_lt
        (fun h => hn ((ad_adjointJordanSemisimpleElement_eq_zero_iff (K := ℝ) x).mp h))
      have hxA : s + realAdjointCentralizerInclusion s z ∈ A := by
        rw [hxs]
        exact hx.2
      have hpoly : IsBilinFormLaplacianPolynomialAnnihilator B hnd (Module.finBasis ℝ M)
          T (X - C c) := by
        unfold IsBilinFormLaplacianPolynomialAnnihilator
        rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, heig, sub_self]
      obtain ⟨e, V, r, he, hi, hA, hQV, hxV, S, hr₀, hzV, heq, hFT, hS, hSP⟩ :=
        exists_realAdjointCentralizerWeightedPolynomialSlice hT hr B hB hnd hSymm
          (Module.finBasis ℝ M) hpoly hs z hz hxA
      let Q := openIntervalBox d (-r) r
      have hzeroQ : (0 : Fin d → ℝ) ∈ Q :=
        mem_openIntervalBox.mpr fun _ ↦ ⟨neg_neg_of_pos hr₀, hr₀⟩
      obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hzeroQ
      let J := realAdjointCentralizerSliceEquiv s hs z hz
      obtain ⟨S', hS', hFW⟩ := exists_jacobianNormalizedRealAdjointSliceFactor he hi J
        (A := chartTarget e) Subset.rfl heq (invariant_restrict hA hW) (neg_lt_self hr₀) hQV
        (inclusion_adjoint (s := s))
      let T₀ := restrictOpenDistribution hA (T - W)
      let D := jacobianNormalizedOpenChartDistribution he hi J hQV Subset.rfl T₀
      have hfactor (g : 𝓓(productTestDomain V Q, ℝ)) :
          D (realAdjointSliceTestSwap Q V g) = (S - S') (productFiberIntegralTest volume g) :=
        congrArg₂ (· - ·) (hFT g) (hFW g)
      let U := realAdjointCentralizerWeightedSliceDistribution (s := s) hxV S
      let U' := realAdjointCentralizerWeightedSliceDistribution (s := s) hxV S'
      let δ := realAdjointCentralizerSliceWeight s
      have hδ : ContDiffOn ℝ ∞ δ V := contDiffOn_realAdjointCentralizerSliceWeight (s := s) hxV
      have hreg₀ : Distribution.IsVanishingOn T₀ (realAdjointRegularSet M) := by
        intro f hf
        change (T - W) (TestFunction.monoCLM ℝ f) = 0
        exact hreg _ (by simpa [hA] using hf)
      have hlocal := isVanishingOn_jacobianNormalizedOpenChartDistribution
        he hi J hQV Subset.rfl T₀ (t := Prod.snd ⁻¹' realAdjointRegularSet Z) hreg₀ (by
          rintro _ ⟨q, ⟨hq, hqU⟩, rfl⟩
          rw [heq (hQV hqU)]
          exact (mem_realAdjointRegularSet_affineSlice_iff hs _ q.1 q.2
            (hxV _ (mem_productTestDomain.mp hqU).2)).mpr hq)
      have hSreg : Distribution.IsVanishingOn (U - U') (realAdjointRegularSet Z) := by
        change Distribution.IsVanishingOn (realAdjointCentralizerWeightedSliceDistribution
          (s := s) hxV (S - S')) (realAdjointRegularSet Z)
        rw [← realAdjointCentralizerWeightedFactorMap_eq_of_factor (s := s) he hi J hQV hxV χ
          hfactor hχ]
        intro f hf
        let g := localScalarMultiplierCLM hδ f
        change D (realAdjointSliceProductTest χ g) = 0
        exact hlocal _ (by
          have hg : tsupport g ⊆ tsupport f := tsupport_mul_subset_left
          refine (closure_minimal ?_ ((isClosed_tsupport g).preimage continuous_snd)).trans
            (preimage_mono (hg.trans hf))
          intro q hq
          change realAdjointSliceProductTest χ g q ≠ 0 at hq
          rw [realAdjointSliceProductTest_apply] at hq
          exact subset_tsupport g (mul_ne_zero_iff.mp hq).2)
      have hrZ := (hasCentralRadical_iff ℝ Z).mp (hasCentralRadical_adjointCentralizer hs)
      let BZ := B.restrict (Z).toSubmodule
      have hBZ : BZ.lieInvariant Z := fun x y z ↦ hB (x : M) (y : M) (z : M)
      have hBZSymm : BZ.IsSymm := ⟨fun x y ↦ hSymm.eq (x : M) (y : M)⟩
      let ν : Measure Z := Measure.addHaar
      have hw' : HasDominatedTestConvergence ν U' := by
        unfold U'
        rw [← realAdjointCentralizerWeightedFactorMap_eq_of_factor (s := s) he hi J hQV hxV χ
          hFW hχ]
        have hchart := (hw.restrict hA).chart (μ := (volume : Measure (Fin d → ℝ)).prod ν)
          he hi J hQV Subset.rfl
        apply hchart.comp ((realAdjointSliceProductTest χ).comp (localScalarMultiplierCLM hδ))
          univ Prod.snd
        · intro t ht
          rw [univ_inter]
          exact Measure.quasiMeasurePreserving_snd.preimage_null ht
        · intro q _
          refine ⟨χ q.1 * δ q.2, fun f => ?_⟩
          rw [ContinuousLinearMap.comp_apply, realAdjointSliceProductTest_apply,
            localScalarMultiplierCLM_apply]
          ring
        · exact fun q hq => (hq (mem_univ q)).elim
      have hU' := isInvariantUnderLinearFields_weightedSliceDistribution (s := s) hxV hS'
      have hEq : U = U' := by
        apply ih _ hlt Z rfl hrZ ν BZ hBZ
          (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) hBZSymm V U U' c
          hS hU' hw' hSreg
        unfold IsBilinFormLaplacianPolynomialAnnihilator at hSP
        rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply] at hSP
        exact sub_eq_zero.mp hSP
      have hSzero : S - S' = 0 := by
        have hδne (w : Z) (hw : w ∈ V) : δ w ≠ 0 :=
          (realAdjointCentralizerSliceWeight_pos (hxV w hw)).ne'
        have hinv := hδ.inv hδne
        apply DFunLike.ext
        intro f
        have hm : localScalarMultiplierCLM hδ (localScalarMultiplierCLM hinv f) = f := by
          ext w
          simp only [localScalarMultiplierCLM_apply, Pi.inv_apply]
          by_cases hw : w ∈ V
          · rw [mul_assoc, inv_mul_cancel₀ (hδne w hw), mul_one]
          · rw [show f w = 0 from f.zero_on_compl hw, zero_mul, zero_mul]
        have h := DFunLike.congr_fun (sub_eq_zero.mpr hEq) (localScalarMultiplierCLM hinv f)
        change (S - S') (localScalarMultiplierCLM hδ (localScalarMultiplierCLM hinv f)) = 0 at h
        change (S - S') f = 0
        simpa only [hm] using h
      have hD : D = 0 := by
        apply DFunLike.ext
        intro f
        let g : 𝓓(productTestDomain V Q, ℝ) :=
          openLinearTestPullbackCLM (ContinuousLinearEquiv.prodComm ℝ Z (Fin d → ℝ)) (by
            ext q
            change (q.2, q.1) ∈ productTestDomain Q V ↔ q ∈ productTestDomain V Q
            rw [mem_productTestDomain, mem_productTestDomain, and_comm]) f
        have hg : realAdjointSliceTestSwap Q V g = f := by
          ext q
          rw [realAdjointSliceTestSwap_apply]
          simp [g]
          rfl
        have h := hfactor g
        change D (realAdjointSliceTestSwap Q V g) = (S - S') (productFiberIntegralTest volume g) at h
        change D f = 0
        simpa only [hg, hSzero, zero_apply] using h
      have hv₀ := isVanishingOn_image_of_jacobianNormalizedOpenChartDistribution_eq_zero
        he hi J hQV Subset.rfl T₀ hD
      have hv : Distribution.IsVanishingOn (T - W) (e '' (productTestDomain Q V : Set _)) := by
        intro f hf
        have ht : tsupport f ⊆ chartTarget e := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := hf hy
          exact e.map_source (hQV hq)
        let g : 𝓓(chartTarget e, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, ht⟩
        have hg : (TestFunction.monoCLM ℝ g : 𝓓(A, ℝ)) = f := by
          ext y
          simp [hA, g]
        have h := hv₀ g hf
        change (T - W) (TestFunction.monoCLM ℝ g) = 0 at h
        exact hg ▸ h
      have hx' : e (0, z) = x := by
        rw [heq (hQV (mem_productTestDomain.mpr ⟨hzeroQ, hzV⟩)), realAdjointAffineSlice,
          adjointParameterProduct_zero, one_apply_eq_self, hxs]
      have hnot : x ∉ Distribution.dsupport (T - W) := (Distribution.notMem_dsupport_iff x).mpr
        ⟨_, hv, (e.isOpen_image_iff_of_subset_source hQV).mpr (productTestDomain Q V).isOpen,
          ⟨(0, z), mem_productTestDomain.mpr ⟨hzeroQ, hzV⟩, hx'⟩⟩
      exact hnot hx.1
    · let : Subsingleton (derivedSeries ℝ M 1) := not_nontrivial_iff_subsingleton.mp hnon
      have had (x : M) : ad ℝ M x = 0 := by
        apply LinearMap.ext
        intro y
        have hxy : ⁅x, y⁆ ∈ derivedSeries ℝ M 1 := by
          change ⁅x, y⁆ ∈ ((derivedSeries ℝ M 1 : LieIdeal ℝ M) : LieSubalgebra ℝ M).toSubmodule
          rw [coe_derivedSeries_one_eq]
          exact Submodule.subset_span ⟨x, y, rfl⟩
        let t : derivedSeries ℝ M 1 := ⟨⁅x, y⁆, hxy⟩
        have ht : t = 0 := Subsingleton.elim t 0
        exact congrArg (fun z : derivedSeries ℝ M 1 ↦ (z : M)) ht
      obtain ⟨y, hy⟩ := LieAlgebra.exists_isRegular ℝ M
      have hall (x : M) : x ∈ realAdjointRegularSet M := by
        change LieAlgebra.IsRegular ℝ x
        rw [LieAlgebra.isRegular_def, had x, ← had y, ← LieAlgebra.isRegular_def]
        exact hy
      apply sub_eq_zero.mp
      apply DFunLike.ext
      intro f
      exact hreg f fun x _ ↦ hall x

/-- A measurable zero extension of a regular representative with locally bounded
adjoint normalization represents the eigendistribution on the entire domain. -/
theorem isLocallyIntegrableRealTestDensity_of_quadraticEigen
    [MeasurableSpace L] [BorelSpace L] {A : Opens L} {v : L → ℂ}
    (hr : radical ℝ L = LieAlgebra.center ℝ L) (μ : Measure L) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    {c : ℂ} (heig : bilinFormLaplacianDistributionAction B hnd (Module.finBasis ℝ L) T = c • T)
    (hm : Measurable v) (hz : ∀ y ∉ realAdjointRegularSet L, v y = 0)
    (hb : HasLocallyBoundedAdjointNormalization A v)
    (hreg : ∀ f : 𝓓(A, ℝ), tsupport (f : L → ℝ) ⊆ realAdjointRegularSet L →
      T f = ∫ y, (f y : ℂ) * v y ∂μ) : IsLocallyIntegrableRealTestDensity μ T A v := by
  have hi := locallyIntegrableOn_of_boundedAdjointNormalization hr μ hm hz hb
  have hinv := isInvariantUnderLinearFields_of_regularRestriction hT hi hz hreg
  let W := Distribution.ofFun A v μ ⊤
  have he (f : 𝓓(A, ℝ)) : W f = ∫ y, (f y : ℂ) * v y ∂μ := by
    simp only [W, Distribution.ofFun_apply hi, Complex.real_smul]
  have heq : T = W := realAdjointDominatedExtension hr μ B hB hnd hSymm A T W c hT hinv
    (hasDominatedTestConvergence_ofFun hi)
    (fun f hf => sub_eq_zero.mpr ((hreg f hf).trans (he f).symm)) heig
  exact ⟨hm, hi, fun f _ => heq ▸ he f⟩

end Langlands.Archimedean
