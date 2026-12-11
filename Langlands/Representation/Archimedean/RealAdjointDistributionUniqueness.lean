import Langlands.Algebra.ReductiveAdjointCentralizer
import Langlands.Representation.Archimedean.RealAdjointSliceRegularity
import Langlands.Representation.Archimedean.RealNilpotentDistributionInjectivity

/-! # Uniqueness from regular restriction for invariant quadratic distributions -/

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

/-- Invariant distributions with a nonzero quadratic polynomial annihilator
are determined by regular restriction, uniformly over open domains and invariant forms. -/
def RealAdjointRegularRestrictionInjective (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] : Prop :=
  radical ℝ L = center ℝ L →
  ∀ (B : LinearMap.BilinForm ℝ L), B.lieInvariant L →
    ∀ (hnd : B.Nondegenerate), B.IsSymm → ∀ (A : Opens L) (T : 𝓓'(A, ℂ)) (p : ℂ[X]),
    IsInvariantUnderLinearFields continuousRealLieAdjoint T →
    Distribution.IsVanishingOn T (realAdjointRegularSet L) →
    p ≠ 0 → IsBilinFormLaplacianPolynomialAnnihilator B hnd (Module.finBasis ℝ L) T p → T = 0

set_option maxHeartbeats 2300000 in
/-- Descent to smaller semisimple centralizers confines singular support
to the adjoint-nilpotent set, where the quadratic polynomial action is injective. -/
theorem realAdjointRegularRestrictionInjective :
    RealAdjointRegularRestrictionInjective L := by
  classical
  suffices h : ∀ n : ℕ, ∀ (M : Type u) [LieRing M] [LieAlgebra ℝ M]
      [FiniteDimensional ℝ M], finrank ℝ M = n → RealAdjointRegularRestrictionInjective M from
    h _ L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hdim hr B hB hnd hSymm A T p hT hreg hp hpoly
    by_cases hnon : Nontrivial (derivedSeries ℝ M 1)
    · let : Nontrivial (derivedSeries ℝ M 1) := hnon
      let : IsKilling ℝ (derivedSeries ℝ M 1) := isKilling_derived_of_radical_eq_center hr
      let : IsKilling ℝ (M ⧸ center ℝ M) := isKilling_centerQuotient hr
      apply realNilpotentDistribution_eq_zero_of_invariantQuadraticPolynomial
        B hnd hSymm hB (Module.finBasis ℝ M) T hT _ hp hpoly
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
      obtain ⟨e, V, r, he, hi, hA, hQV, hxV, S, hr₀, hzV, heq, hfactor, hS, hSP⟩ :=
        exists_realAdjointCentralizerWeightedPolynomialSlice hT hr B hB hnd hSymm
          (Module.finBasis ℝ M) hpoly hs z hz hxA
      let Q := openIntervalBox d (-r) r
      have hzeroQ : (0 : Fin d → ℝ) ∈ Q :=
        mem_openIntervalBox.mpr fun _ ↦ ⟨neg_neg_of_pos hr₀, hr₀⟩
      obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hzeroQ
      let J := realAdjointCentralizerSliceEquiv s hs z hz
      let T₀ := restrictOpenDistribution hA T
      let D := jacobianNormalizedOpenChartDistribution he hi J hQV Subset.rfl T₀
      let W := realAdjointCentralizerWeightedSliceDistribution (s := s) hxV S
      let δ := realAdjointCentralizerSliceWeight s
      have hδ : ContDiffOn ℝ ∞ δ V := contDiffOn_realAdjointCentralizerSliceWeight (s := s) hxV
      have hreg₀ : Distribution.IsVanishingOn T₀ (realAdjointRegularSet M) := by
        intro f hf
        change T (TestFunction.monoCLM ℝ f) = 0
        exact hreg _ (by simpa [hA] using hf)
      have hlocal := isVanishingOn_jacobianNormalizedOpenChartDistribution
        he hi J hQV Subset.rfl T₀ (t := Prod.snd ⁻¹' realAdjointRegularSet Z) hreg₀ (by
          rintro _ ⟨q, ⟨hq, hqU⟩, rfl⟩
          rw [heq (hQV hqU)]
          exact (mem_realAdjointRegularSet_affineSlice_iff hs _ q.1 q.2
            (hxV _ (mem_productTestDomain.mp hqU).2)).mpr hq)
      have hSreg : Distribution.IsVanishingOn W (realAdjointRegularSet Z) := by
        change Distribution.IsVanishingOn (realAdjointCentralizerWeightedSliceDistribution
          (s := s) hxV S) (realAdjointRegularSet Z)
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
      have hW : W = 0 := ih _ hlt Z rfl hrZ BZ hBZ _ hBZSymm V W p hS hSreg hp hSP
      have hSzero : S = 0 := by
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
        have h := DFunLike.congr_fun hW (localScalarMultiplierCLM hinv f)
        change S (localScalarMultiplierCLM hδ (localScalarMultiplierCLM hinv f)) = 0 at h
        change S f = 0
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
        change D (realAdjointSliceTestSwap Q V g) = S (productFiberIntegralTest volume g) at h
        change D f = 0
        simpa only [hg, hSzero, zero_apply] using h
      have hv₀ := isVanishingOn_image_of_jacobianNormalizedOpenChartDistribution_eq_zero
        he hi J hQV Subset.rfl T₀ hD
      have hv : Distribution.IsVanishingOn T (e '' (productTestDomain Q V : Set _)) := by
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
        change T (TestFunction.monoCLM ℝ g) = 0 at h
        exact hg ▸ h
      have hx' : e (0, z) = x := by
        rw [heq (hQV (mem_productTestDomain.mpr ⟨hzeroQ, hzV⟩)), realAdjointAffineSlice,
          adjointParameterProduct_zero, one_apply_eq_self, hxs]
      have hnot : x ∉ Distribution.dsupport T := (Distribution.notMem_dsupport_iff x).mpr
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
      apply DFunLike.ext
      intro f
      exact hreg f fun x _ ↦ hall x

/-- An adjoint-invariant distribution satisfying a nonzero polynomial in the
quadratic action is zero if its restriction to the regular locus is zero. -/
theorem realAdjointDistribution_eq_zero_of_vanishingOn_regular
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (hr : radical ℝ L = center ℝ L) (B : LinearMap.BilinForm ℝ L)
    (hB : B.lieInvariant L) (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (b : Basis ι ℝ L)
    {A : Opens L} {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (hreg : Distribution.IsVanishingOn T (realAdjointRegularSet L))
    {p : ℂ[X]} (hp : p ≠ 0)
    (hpoly : IsBilinFormLaplacianPolynomialAnnihilator B hnd b T p) : T = 0 := by
  have hb : bilinFormLaplacianDistributionAction (Ω := A) B hnd b =
      bilinFormLaplacianDistributionAction B hnd (Module.finBasis ℝ L) := by
    apply LinearMap.ext
    intro D
    apply DFunLike.ext
    intro f
    have hf : bilinFormLaplacianTestCLM B hnd b f =
        bilinFormLaplacianTestCLM B hnd (Module.finBasis ℝ L) f := by
      ext x
      rw [bilinFormLaplacianTestCLM_apply, bilinFormLaplacianTestCLM_apply,
        bilinFormLaplacian_basis_independent B hnd b (Module.finBasis ℝ L)]
    simp only [bilinFormLaplacianDistributionAction_apply, hf]
  apply realAdjointRegularRestrictionInjective hr B hB hnd hSymm A T p hT hreg hp
  change aeval (bilinFormLaplacianDistributionAction B hnd (Module.finBasis ℝ L)) p T = 0
  rwa [← hb]

end Langlands.Archimedean
