import Langlands.Representation.Archimedean.HarishChandraExponentialCartanWeight
import Langlands.Representation.Archimedean.HarishChandraFixedNormTransport
import Langlands.Representation.Archimedean.RealAdjointCentralizerWeightHarmonic
import Langlands.Representation.Archimedean.RealReductiveTransverseWeightPotential
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function LieAlgebra Module NormedSpace TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Analysis
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
open private bilinFormLaplacian_compCLM_at bilinFormLaplacian_congr_at from
  Langlands.Representation.Archimedean.RealAdjointCentralizerWeightHarmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
private abbrev potentialFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => potentialFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- The zeroth-order potential of the half-density on the fixed slice. -/
def exponentialSliceDensityPotential (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E) : Fixed(a) → ℝ :=
  bilinFormLaplacianWeightPotential (harishChandraFixedInvariantForm I hclass a)
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha)
    (fixedExponentialSliceHalfDensity I a L)

variable (a : G) (s : realAdjointFixedSubalgebra I a)

local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "R" => LinearMap.range (ad ℝ (F(a)) s)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable {C : LieSubalgebra ℝ (GroupLieAlgebra I G)}
  [C.complexification.IsCartanSubalgebra] [(derivedCartan C.complexification).IsCartanSubalgebra]
  [IsKilling ℂ (ComplexGroupLieAlgebra I G ⧸ center ℂ (ComplexGroupLieAlgebra I G))]
  [IsKilling ℂ (derivedSeries ℂ (ComplexGroupLieAlgebra I G) 1)]

local notation "J" => derivedCartan C.complexification
local notation "P" => IsKilling.rootSystem (J)

private theorem bilinFormLaplacian_eq_re_eigenvalue_of_eventuallyEq
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Basis ι ℝ V)
    {w : V → ℝ} {p : V → ℂ} {x : V} (hw : ContDiffAt ℝ 2 w x) (hp : ContDiffAt ℝ 2 p x)
    (k eigenvalue : ℂ) (hlocal : (fun y => (w y : ℂ)) =ᶠ[𝓝 x] fun y => k * p y)
    (heigen : bilinFormLaplacian B hB b p x = eigenvalue * p x) :
    bilinFormLaplacian B hB b w x = eigenvalue.re * w x := by
  let A : ℂ →L[ℝ] ℂ := k • ContinuousLinearMap.id ℝ ℂ
  have heq : ((bilinFormLaplacian B hB b w x : ℝ) : ℂ) = eigenvalue * (w x : ℂ) := by
    calc
      _ = bilinFormLaplacian B hB b (Complex.ofRealCLM ∘ w) x :=
        (bilinFormLaplacian_compCLM_at B hB b hw Complex.ofRealCLM).symm
      _ = bilinFormLaplacian B hB b (A ∘ p) x := bilinFormLaplacian_congr_at B hB b hlocal
      _ = k * (eigenvalue * p x) := by
        rw [bilinFormLaplacian_compCLM_at B hB b hp A, heigen]
        rfl
      _ = eigenvalue * (w x : ℂ) := by
        have h : (w x : ℂ) = k * p x := hlocal.self_of_nhds
        rw [h]
        ring
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using
    congrArg Complex.re heq

set_option maxHeartbeats 2000000 in
/-- The half-density potential is locally constant along a common regular
    Cartan, with value given by the Cartan denominator eigenvalue. -/
theorem eventuallyEq_exponentialSliceDensityPotential_of_cartan
    [IsLieAbelian (adjointCentralizer (K := ℝ) s)]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (hclass : IsHarishChandraClass (G := G) I)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    (hs : (ad ℝ (F(a)) s).IsSemisimple)
    (hC : C ≤ F(a)) (e : Z ≃ₗ[ℝ] C)
    (he : ∀ y, (e y : 𝔤) = ((y : F(a)) : 𝔤))
    (hR : CartanRootDecomposition C.complexification) (c : CartanWeightBasis C.complexification ι)
    (hD : CartanRootDecomposition (J)) (d : CartanWeightBasis (J) κ) (b : (P).Base)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (fun z : Fixed(a) => fixedExponentialSliceDensity I a L (0, z)) U)
    (hpos : ∀ z : Fixed(a), z ∈ U → 0 < fixedExponentialSliceDensity I a L (0, z))
    (x : Z) (hx : adjointTransverseDeterminant s x ≠ 0) (hxU : (x : F(a)) ∈ U) :
    ∃ eigenvalue : ℝ, (fun y : Z => exponentialSliceDensityPotential I hclass a ha L (y : F(a))) =ᶠ[𝓝 x]
      fun _ => eigenvalue := by
  let σ (z : Fixed(a)) := fixedExponentialSliceDensity I a L (0, z)
  let δ := fixedExponentialSliceHalfDensity I a L
  let δL := adjointTransverseWeight s
  let w := exponentialCartanWeightedHalfDensity I a s L
  let B₀ := harishChandraInvariantForm I hclass
  let B : LinearMap.BilinForm ℝ (F(a)) := harishChandraFixedInvariantForm I hclass a
  let hB := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  have hI₀ : B₀.lieInvariant 𝔤 := by
    intro u v z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, harishChandraInvariantForm_apply_lie I hclass]
  have hI : B.lieInvariant (F(a)) := fun u v z => hI₀ (u : 𝔤) (v : 𝔤) (z : 𝔤)
  let hS := harishChandraFixedInvariantForm_isSymm I hclass a
  let BZ := B.restrict (Z).toSubmodule
  let hZ := nondegenerate_restrict_adjointCentralizer B hI hB hS hs
  let bZ := finBasis ℝ Z
  let bF := finBasis ℝ (F(a))
  let j₀ : Z →ₗ[ℝ] Fixed(a) := (Z).incl.toLinearMap
  let j : Z →L[ℝ] Fixed(a) := j₀.toContinuousLinearMap
  let eigenvalue := cartanDenominatorEigenvalue I BZ hZ bZ e.toLinearMap b
  let p := cartanExponentialWeylDenominator I a e.toLinearMap d b
  have hform (y z : Z) : BZ y z = B₀ (e y : 𝔤) (e z : 𝔤) := by
    rw [he y, he z]
    rfl
  have hCnd : (B₀.restrict C.toSubmodule).Nondegenerate := by
    have hc : B₀.restrict C.toSubmodule = LinearMap.BilinForm.congr e BZ := by
      ext y z
      change B₀ (y : 𝔤) (z : 𝔤) = _
      rw [LinearMap.BilinForm.congr_apply, hform, e.apply_symm_apply, e.apply_symm_apply]
    rw [hc]
    exact hZ.congr e
  have heigen (y : Z) : bilinFormLaplacian BZ hZ bZ p y = eigenvalue * p y :=
    bilinFormLaplacian_cartanExponentialWeylDenominator I a d e b B₀ hI₀
      (harishChandraInvariantForm_isSymm I hclass) hCnd BZ hZ bZ hform y
  have hp : ContDiff ℝ ∞ p := contDiff_cartanExponentialWeylDenominator I a e.toLinearMap d b
  have hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hpos z hz).ne'
  have hδpos (z : Fixed(a)) (hz : z ∈ U) : 0 < δ z := Real.sqrt_pos.mpr (hpos z hz)
  have hInv (u : F(a)) {z : Fixed(a)} (hz : z ∈ U) : fderiv ℝ δ z (ad ℝ (F(a)) u z) = 0 := by
    have hd := (hσ.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hσu := fderiv_fixedExponentialSliceDensity_zero_fst_apply_adjoint I hclass a ha L u z hd
    have he := exponentialSliceFixedAdjointField_apply I a ha u z
    have hσu' : fderiv ℝ σ z (ad ℝ (F(a)) u z) = 0 :=
      (congrArg (fun v : Fixed(a) => fderiv ℝ σ z v) he).symm.trans hσu
    have hder := ((Real.hasStrictDerivAt_sqrt (hpos z hz).ne').hasDerivAt.comp_hasFDerivAt z
      hd.hasFDerivAt).fderiv
    change fderiv ℝ δ z = _ at hder
    rw [hder]
    change _ * fderiv ℝ σ z (ad ℝ (F(a)) u z) = 0
    rw [hσu', mul_zero]
  have hr : radical ℝ (F(a)) = center ℝ (F(a)) := by
    let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
    exact (hasCentralRadical_iff ℝ (F(a))).mp
      (hasCentralRadical_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
        (isCompl_adjoint_fixed I a ha))
  have hop : ∀ᶠ y : Z in 𝓝 x, j y ∈ U :=
    j.continuous.continuousAt.eventually (U.isOpen.mem_nhds hxU)
  have hinv : ∀ᶠ y : Z in 𝓝 x, adjointTransverseDeterminant s y ≠ 0 :=
    (contDiff_adjointTransverseDeterminant s).continuous.continuousAt.eventually_ne hx
  refine ⟨eigenvalue.re, ?_⟩
  filter_upwards [hop, hinv] with y hyU hy
  have hy₂ : ContDiffAt ℝ 2 δ (j y) :=
    (hδ.contDiffAt (U.isOpen.mem_nhds hyU)).of_le (by simp)
  have hδL₂ : ContDiffAt ℝ 2 δL y := (contDiffAt_adjointTransverseWeight hy).of_le (by simp)
  have hw₂ : ContDiffAt ℝ 2 w y := hδL₂.mul (hy₂.comp y j.contDiff.contDiffAt)
  obtain ⟨k, _, hlocal⟩ :=
    eventuallyEq_exponentialCartanWeightedHalfDensity_cartanDenominator I a s (C := C) ha L hs hC e he
      hR c hD d b y hy (hpos _ hyU)
  have hp₂ : ContDiffAt ℝ 2 p y := hp.contDiffAt.of_le (by simp)
  have hwEq : bilinFormLaplacian BZ hZ bZ w y = eigenvalue.re * w y :=
    bilinFormLaplacian_eq_re_eigenvalue_of_eventuallyEq (V := Z)
      BZ hZ bZ (w := w) (p := p) (x := y) hw₂ hp₂ k eigenvalue hlocal (heigen y)
  have hδL : bilinFormLaplacian BZ hZ bZ δL y = 0 :=
    bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_radical_eq_center hr B hI hB hS hs bZ hy
  let T := adjointCentralizerTransverseAction s y
  have hT : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hy)
  let t := LinearEquiv.ofInjectiveEndo T
    (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot T).mp hT))
  have hUy : ∀ᶠ z : Fixed(a) in 𝓝 (j y), z ∈ U := U.isOpen.mem_nhds hyU
  have hrad := bilinFormLaplacian_fixed_adjointCentralizer_weighted I (a := a) (s := s) B hI hB hS hs bF bZ
    (x := y) t rfl hy₂ (fun u => hUy.mono fun z hz => hInv u hz)
  have hn : δL y ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hy)).ne'
  change bilinFormLaplacian BZ hZ bZ w y =
    δL y * bilinFormLaplacian B hB bF δ (j y) + bilinFormLaplacian BZ hZ bZ δL y * δ (j y) at hrad
  rw [hδL, zero_mul, add_zero] at hrad
  have hf : bilinFormLaplacian B hB bF δ (j y) = eigenvalue.re * δ (j y) := by
    apply mul_left_cancel₀ hn
    rw [← hrad, hwEq]
    change eigenvalue.re * (δL y * δ (j y)) = _
    ring
  exact (div_eq_iff (hδpos (j y) hyU).ne').mpr hf

end Langlands.Archimedean
