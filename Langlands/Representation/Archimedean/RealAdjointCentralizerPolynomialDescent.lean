import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.Representation.Archimedean.RealAdjointCentralizerHarmonicSliceAction

/-! # Quadratic polynomial descent to weighted real centralizer slices -/

noncomputable section

open Set Filter Module MeasureTheory TopologicalSpace Polynomial
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section PolynomialAction

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype ι] [DecidableEq ι] {A A₀ : Opens X}

/-- The quadratic polynomial equation on distributions over an open domain. -/
def IsBilinFormLaplacianPolynomialAnnihilator (B : LinearMap.BilinForm ℝ X) (hB : B.Nondegenerate)
    (b : Basis ι ℝ X) (T : 𝓓'(A, ℂ)) (p : ℂ[X]) : Prop :=
  aeval (bilinFormLaplacianDistributionAction (Ω := A) B hB b) p T = 0

omit [FiniteDimensional ℝ X] in
theorem IsBilinFormLaplacianPolynomialAnnihilator.restrictOpen (hA₀ : A₀ ≤ A)
    {B : LinearMap.BilinForm ℝ X} {hB : B.Nondegenerate} {b : Basis ι ℝ X}
    {T : 𝓓'(A, ℂ)} {p : ℂ[X]}
    (hT : IsBilinFormLaplacianPolynomialAnnihilator B hB b T p) :
    IsBilinFormLaplacianPolynomialAnnihilator B hB b (restrictOpenDistribution hA₀ T) p := by
  let R : 𝓓'(A, ℂ) →ₗ[ℂ] 𝓓'(A₀, ℂ) :=
    { toFun := restrictOpenDistribution hA₀
      map_add' := fun T S ↦ by apply DFunLike.ext; intro f; rfl
      map_smul' := fun c T ↦ by apply DFunLike.ext; intro f; rfl }
  have hR := Langlands.LinearAlgebra.aeval_intertwines
    (f := bilinFormLaplacianDistributionAction (Ω := A) B hB b)
    (g := bilinFormLaplacianDistributionAction (Ω := A₀) B hB b) R
    (LinearMap.ext fun S ↦
      (restrictOpenDistribution_bilinFormLaplacianDistributionAction hA₀ B hB b S).symm) p
  unfold IsBilinFormLaplacianPolynomialAnnihilator at hT ⊢
  exact (LinearMap.congr_fun hR T).trans (by rw [LinearMap.comp_apply, hT, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem restrictOpen_isInvariantUnderLinearFields (hA₀ : A₀ ≤ A)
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

end PolynomialAction

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem realAdjointCentralizerInclusion_adjoint_eq_bracket (y w : Z) :
    realAdjointCentralizerInclusion s (continuousRealLieAdjoint y w) =
      ⁅(y : L), s + realAdjointCentralizerInclusion s w⁆ := by
  have hys : ⁅(y : L), s⁆ = 0 := by
    rw [← lie_skew, (mem_adjointCentralizer_iff s (y : L)).mp y.2, neg_zero]
  change ⁅(y : L), (w : L)⁆ = ⁅(y : L), s + (w : L)⁆
  rw [lie_add, hys, zero_add]

section FixedChart

variable {d : ℕ}

local notation "O" => Fin d → ℝ
local notation "ChartSpace" => O × Z

set_option maxHeartbeats 1300000 in
/-- Every polynomial in the ambient quadratic operator descends to the same
polynomial in the centralizer quadratic operator on the weighted factor. -/
theorem realAdjointCentralizerWeightedFactorMap_aeval
    {e : OpenPartialHomeomorph ChartSpace L} {b : Fin d → L} {V : Opens Z} {l r : ℝ}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (M : ChartSpace ≃L[ℝ] L) (hlr : l < r)
    (hU : productTestDomain (openIntervalBox d l r) V ≤ chartSource e)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ e.source, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    (hxV : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (hr : LieAlgebra.radical ℝ L = LieAlgebra.center ℝ L)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bL : Basis ι ℝ L)
    (χ : 𝓓(openIntervalBox d l r, ℝ)) (hχ : (∫ q, χ q) = 1)
    {T : 𝓓'(chartTarget e, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (p : ℂ[X]) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    let F := realAdjointCentralizerWeightedFactorMap he hi M hU hxV χ
    F (aeval (bilinFormLaplacianDistributionAction B hnd bL) p T) =
      aeval (bilinFormLaplacianDistributionAction (E := Z) (Ω := V)
        BZ hZ (Module.finBasis ℝ Z)) p (F T) := by
  intro BZ hZ F
  let A := chartTarget e
  let Δ := bilinFormLaplacianDistributionAction (Ω := A) B hnd bL
  let ΔZ := bilinFormLaplacianDistributionAction (E := Z) (Ω := V)
    BZ hZ (Module.finBasis ℝ Z)
  let K : Submodule ℂ 𝓓'(A, ℂ) :=
    ⨅ y : L, LinearMap.ker (linearFieldDistributionAction (continuousRealLieAdjoint y))
  have hK (U : 𝓓'(A, ℂ)) : U ∈ K ↔ IsInvariantUnderLinearFields continuousRealLieAdjoint U := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hΔ (U : 𝓓'(A, ℂ)) (hU : U ∈ K) : Δ U ∈ K := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hU ⊢
    intro y
    have hc := (commute_bilinFormLaplacianDistributionAction_linearField (Ω := A)
      B hnd bL (continuousRealLieAdjoint y) (hB y)).symm
    change linearFieldDistributionAction (continuousRealLieAdjoint y) (Δ U) = 0
    rw [show linearFieldDistributionAction (continuousRealLieAdjoint y) (Δ U) =
      Δ (linearFieldDistributionAction (continuousRealLieAdjoint y) U) from
      LinearMap.congr_fun hc.eq U, hU y, map_zero]
  let ΔK := Δ.restrict (fun {U} hU ↦ hΔ U hU)
  let F₀ := F.comp K.subtype
  have hF (U : K) : F₀ (ΔK U) = ΔZ (F₀ U) := by
    obtain ⟨S, _, hS⟩ := exists_jacobianNormalizedRealAdjointSliceFactor he hi M
      (A := A) Subset.rfl hf ((hK U).mp U.2) hlr hU
      (realAdjointCentralizerInclusion_adjoint_eq_bracket (s := s))
    exact realAdjointCentralizerWeightedFactorMap_bilinFormLaplacian he hi M hU hxV χ
      hf hs hx hr B hB hnd hSymm bL (Module.finBasis ℝ P) ((hK U).mp U.2) hS hχ
  let T₀ : K := ⟨T, (hK T).mpr hT⟩
  have hincl := Langlands.LinearAlgebra.aeval_intertwines (f := ΔK) (g := Δ)
    K.subtype (LinearMap.ext fun _ ↦ rfl) p
  have hF₀ := Langlands.LinearAlgebra.aeval_intertwines (f := ΔK) (g := ΔZ) F₀
    (LinearMap.ext fun U ↦ (hF U).symm) p
  change F (aeval Δ p T) = aeval ΔZ p (F T)
  exact (congrArg F (LinearMap.congr_fun hincl T₀)).trans (LinearMap.congr_fun hF₀ T₀).symm

end FixedChart

section Existence

local notation "d" => Module.finrank ℝ P
local notation "O" => Fin d → ℝ
local notation "ChartSpace" => O × Z

set_option maxHeartbeats 1800000 in
/-- Near a point of the affine slice with an invertible transverse action,
an invariant distribution with a quadratic polynomial annihilator has an
invariant weighted slice factor with the same polynomial annihilator. -/
theorem exists_realAdjointCentralizerWeightedPolynomialSlice
    {A : Opens L} {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (hr : LieAlgebra.radical ℝ L = LieAlgebra.center ℝ L)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (bL : Basis ι ℝ L)
    {p : ℂ[X]} (hTP : IsBilinFormLaplacianPolynomialAnnihilator B hnd bL T p)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (hAz : s + realAdjointCentralizerInclusion s z ∈ A) :
    ∃ (e : OpenPartialHomeomorph ChartSpace L) (V : Opens Z) (r : ℝ)
      (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
      (hA : chartTarget e ≤ A)
      (hQV : productTestDomain (openIntervalBox d (-r) r) V ≤ chartSource e)
      (hxV : ∀ w ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + w)))
      (S : 𝓓'(V, ℂ)),
      0 < r ∧ z ∈ V ∧
      EqOn e (realAdjointAffineSlice (realAdjointCentralizerDirections s) s
        (realAdjointCentralizerInclusion s)) e.source ∧
      (∀ f, jacobianNormalizedOpenChartDistribution he hi
        (realAdjointCentralizerSliceEquiv s hs z hz) hQV Subset.rfl
        (restrictOpenDistribution hA T) (realAdjointSliceTestSwap (openIntervalBox d (-r) r) V f) =
          S (productFiberIntegralTest volume f)) ∧
      IsInvariantUnderLinearFields continuousRealLieAdjoint
        (realAdjointCentralizerWeightedSliceDistribution hxV S) ∧
      IsBilinFormLaplacianPolynomialAnnihilator (X := Z) (B.restrict (Z).toSubmodule)
        (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) (Module.finBasis ℝ Z)
        (realAdjointCentralizerWeightedSliceDistribution hxV S) p := by
  classical
  let b := realAdjointCentralizerDirections s
  let j := realAdjointCentralizerInclusion s
  let M := realAdjointCentralizerSliceEquiv s hs z hz
  obtain ⟨e₀, he₀z, hA₀, hf₀, he₀, hi₀⟩ := exists_realAdjointAffineSlice_chart b s j z M
    A.isOpen hAz (realAdjointCentralizerSliceEquiv_apply s hs z hz)
  let U := {q : ChartSpace | adjointTransverseDeterminant s (⟨s, lie_self s⟩ + q.2) ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun ((contDiff_adjointTransverseDeterminant s).continuous.comp
      (continuous_const.add continuous_snd)) continuous_const
  let e := e₀.restrOpen U hU
  have hez : (0, z) ∈ e.source := ⟨he₀z, adjointTransverseDeterminant_ne_zero_of_isUnit hz⟩
  have he : ContDiffOn ℝ ∞ e e.source := he₀.mono inter_subset_left
  have hi : ContDiffOn ℝ ∞ e.symm e.target := hi₀.mono inter_subset_left
  have hf : EqOn e (realAdjointAffineSlice b s j) e.source := hf₀.mono inter_subset_left
  have hA : chartTarget e ≤ A := inter_subset_left.trans hA₀
  have hx (q : ChartSpace) (hq : q ∈ e.source) :
      IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + q.2)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq.2)
  obtain ⟨U₀, V₀, hU₀, hU₀zero, hV₀, hV₀z, hprod⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hez)
  obtain ⟨r, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds hU₀zero)
  let Q := openIntervalBox d (-r) r
  let V : Opens Z := ⟨V₀, hV₀⟩
  have hQV : productTestDomain Q V ≤ chartSource e := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := mem_productTestDomain.mp hq
    refine hprod ⟨hball ?_, hq₂⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀]
    intro i
    exact abs_lt.mpr (mem_openIntervalBox.mp hq₁ i)
  have hzeroQ : (0 : O) ∈ Q := mem_openIntervalBox.mpr fun _ ↦ ⟨neg_neg_of_pos hr₀, hr₀⟩
  have hxV (w : Z) (hw : w ∈ V) :
      IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + w)) :=
    hx (0, w) (hQV (mem_productTestDomain.mpr ⟨hzeroQ, hw⟩))
  let T₀ := restrictOpenDistribution hA T
  have hT₀ := restrictOpen_isInvariantUnderLinearFields hA hT
  have hT₀P := hTP.restrictOpen hA
  have hlr : -r < r := neg_lt_self hr₀
  obtain ⟨S, hS, hfactor⟩ := exists_jacobianNormalizedRealAdjointSliceFactor he hi M
    (A := chartTarget e) Subset.rfl hf hT₀ hlr hQV
    (realAdjointCentralizerInclusion_adjoint_eq_bracket (s := s))
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hzeroQ
  have heq := realAdjointCentralizerWeightedFactorMap_aeval he hi hf M hlr hQV hs hx hxV
    hr B hB hnd hSymm bL χ hχ hT₀ p
  refine ⟨e, V, r, he, hi, hA, hQV, hxV, S, hr₀, hV₀z, hf, hfactor,
    isInvariantUnderLinearFields_weightedSliceDistribution hxV hS, ?_⟩
  change aeval (bilinFormLaplacianDistributionAction _ _ _) p
    (realAdjointCentralizerWeightedSliceDistribution hxV S) = 0
  rw [← realAdjointCentralizerWeightedFactorMap_eq_of_factor he hi M hQV hxV χ hfactor hχ, ← heq]
  exact (congrArg (realAdjointCentralizerWeightedFactorMap he hi M hQV hxV χ)
    (show aeval (bilinFormLaplacianDistributionAction B hnd bL) p T₀ = 0 from hT₀P)).trans
      (map_zero _)

end Existence

end Langlands.Archimedean
