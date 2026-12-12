import Langlands.Representation.Archimedean.HarishChandraExponentialSliceCartan
import Langlands.Representation.Archimedean.HarishChandraSlicePotentialInvariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function LieAlgebra MeasureTheory Module NormedSpace TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold
open private dense_fixedLieRegular from Langlands.Representation.Archimedean.HarishChandraExponentialSliceRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
private abbrev potentialFixedSpace (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => potentialFixedSpace I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- The value of the slice density potential at its base point. -/
def exponentialSliceDensityPotentialAtZero (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E) : ℝ :=
  exponentialSliceDensityPotential I hclass a ha L 0

variable {a : G} {s : realAdjointFixedSubalgebra I a}

local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

set_option maxHeartbeats 1500000 in
private theorem fderiv_exponentialSliceDensityPotential_eq_zero_of_commonCartan
    (hclass : IsHarishChandraClass (G := G) I)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    (hs : (ad ℝ (F(a)) s).IsSemisimple)
    (hC : IsToralLieSubalgebra ((Z).map (F(a)).incl))
    (hCC : (((Z).map (F(a)).incl).complexification).IsCartanSubalgebra)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (fun z : Fixed(a) => fixedExponentialSliceDensity I a L (0, z)) U)
    (hpos : ∀ z : Fixed(a), z ∈ U → 0 < fixedExponentialSliceDensity I a L (0, z))
    (hsU : s ∈ U) :
    fderiv ℝ (exponentialSliceDensityPotential I hclass a ha L) s = 0 := by
  classical
  let C := (Z).map (F(a)).incl
  let eL : Z ≃ₗ⁅ℝ⁆ C := (Z).equivMapOfInjective (F(a)).incl Subtype.val_injective
  let e := eL.toLinearEquiv
  have he (y : Z) : (e y : 𝔤) = ((y : F(a)) : 𝔤) := rfl
  have hCF : C ≤ F(a) := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  let : IsLieAbelian Z := ⟨fun u v =>
    eL.injective (((eL.map_lie u v).trans (hC.1 (eL u) (eL v))).trans eL.map_zero.symm)⟩
  let : HasCentralRadical ℝ 𝔤 := (hasCentralRadical_iff ℝ 𝔤).mpr hclass.1
  let : HasCentralRadical ℂ 𝔤ℂ :=
    LieCentralRadical.hasCentralRadical_baseChange_restrictScalars (k := ℝ) (F := ℝ) (K := ℂ) (L := 𝔤)
  have hr := HasCentralRadical.radical_eq_center (R := ℂ) (L := 𝔤ℂ)
  let : IsKilling ℂ (𝔤ℂ ⧸ center ℂ 𝔤ℂ) := isKilling_centerQuotient hr
  let D := derivedSeries ℂ 𝔤ℂ 1
  let : IsKilling ℂ D := isKilling_derived_of_radical_eq_center hr
  let : C.complexification.IsCartanSubalgebra := hCC
  let J := derivedCartan C.complexification
  let : J.IsCartanSubalgebra := derivedCartan_isCartan C.complexification
  let : HasTrivialRadical ℂ D := (hasTrivialRadical_iff_isKilling ℂ D).mpr inferInstance
  let : HasCentralRadical ℂ D := hasCentralRadical_of_radical_le ℂ D (by
    rw [(hasTrivialRadical_iff ℂ D).mp (inferInstance : HasTrivialRadical ℂ D)]
    exact bot_le)
  let b := Classical.choice (IsKilling.rootSystem J).nonempty_base
  let hR := cartanRootDecomposition C.complexification
  let hD := cartanRootDecomposition J
  obtain ⟨n, ⟨c⟩⟩ := hR.exists_weightBasis
  obtain ⟨m, ⟨d⟩⟩ := hD.exists_weightBasis
  let s₀ : Z := ⟨s, lie_self s⟩
  have hdet : adjointTransverseDeterminant s s₀ ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).mp (isUnit_adjointCentralizerTransverseAction_self hs)).ne_zero
  obtain ⟨r, hlocal⟩ := eventuallyEq_exponentialSliceDensityPotential_of_cartan I a s
    (C := C) hclass ha L hs hCF e he hR c hD d b hσ hpos s₀ hdet hsU
  let V := exponentialSliceDensityPotential I hclass a ha L
  let j₀ : Z →ₗ[ℝ] Fixed(a) := (Z).incl.toLinearMap
  let j : Z →L[ℝ] Fixed(a) := j₀.toContinuousLinearMap
  have hV : DifferentiableAt ℝ V s :=
    ((contDiffOn_exponentialSliceDensityPotential I hclass a ha L hσ hpos).contDiffAt
      (U.isOpen.mem_nhds hsU)).differentiableAt (by simp)
  have hCartan : ∀ y : Z, fderiv ℝ V s (j y) = 0 := by
    have h : fderiv ℝ (V ∘ j) s₀ = 0 := (hlocal.fderiv_eq (𝕜 := ℝ)).trans (by simp)
    have hcomp := (hV.hasFDerivAt.comp s₀ j.hasFDerivAt).fderiv
    intro y
    exact DFunLike.congr_fun (hcomp.symm.trans h) y
  have hOrbit : ∀ y : LinearMap.range (ad ℝ (F(a)) s), fderiv ℝ V s (y : F(a)) = 0 := by
    rintro ⟨_, u, rfl⟩
    have h := fderiv_exponentialSliceDensityPotential_apply_adjoint I hclass a ha L (-u) s hV
    have heq : ad ℝ (F(a)) (-u) s = ad ℝ (F(a)) s u := by
      change ⁅-u, s⁆ = ⁅s, u⁆
      rw [neg_lie, lie_skew]
    exact (congrArg (fun z : Fixed(a) => fderiv ℝ V s z) heq).symm.trans h
  apply ContinuousLinearMap.ext
  intro y
  let W := LinearMap.range (ad ℝ (F(a)) s)
  let f := (Z).toSubmodule.prodEquivOfIsCompl W (isCompl_adjointCentralizer_range hs)
  have hy : ((f.symm y).1 : F(a)) + ((f.symm y).2 : F(a)) = y := f.apply_symm_apply y
  let l : Fixed(a) →L[ℝ] ℝ := fderiv ℝ V s
  calc
    fderiv ℝ V s y = l (j (f.symm y).1 + (show Fixed(a) from ((f.symm y).2 : F(a)))) :=
      congrArg l hy.symm
    _ = l (j (f.symm y).1) + l ((f.symm y).2 : F(a)) := map_add l _ _
    _ = 0 := (congrArg₂ (· + ·) (hCartan (f.symm y).1) (hOrbit (f.symm y).2)).trans (zero_add 0)
    _ = (0 : Fixed(a) →L[ℝ] ℝ) y := rfl

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1200000 in
/-- On a neighborhood of the base point of an exponential slice, the
    half-density potential equals its value at the base point. -/
theorem eventuallyEq_exponentialSliceDensityPotential_atZero
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    {U : Opens Fixed(a)} (hU : (0 : Fixed(a)) ∈ U)
    (hσ : ContDiffOn ℝ ∞ (fun z : Fixed(a) => fixedExponentialSliceDensity I a L (0, z)) U)
    (hpos : ∀ z : Fixed(a), z ∈ U → 0 < fixedExponentialSliceDensity I a L (0, z)) :
    exponentialSliceDensityPotential I hclass a ha L =ᶠ[𝓝 (0 : Fixed(a))]
      fun _ => exponentialSliceDensityPotentialAtZero I hclass a ha L := by
  let V := exponentialSliceDensityPotential I hclass a ha L
  have hV := contDiffOn_exponentialSliceDensityPotential I hclass a ha L hσ hpos
  have hC := eventually_exponentialSliceCartan_of_isRegular I hclass μ a ha
  have hR := eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hclass μ a ha
  have hreg : ∀ᶠ y : Fixed(a) in 𝓝 0,
      y ∈ U ∧ (LieAlgebra.IsRegular ℝ (show F(a) from y) → fderiv ℝ V y = 0) := by
    have hU₀ : ∀ᶠ y : Fixed(a) in 𝓝 0, y ∈ U := U.isOpen.mem_nhds hU
    filter_upwards [hU₀, hC, hR] with y hyU hyC hyR
    refine ⟨hyU, fun hy => ?_⟩
    have hreg := hyR.mpr hy
    obtain ⟨_, hsemi, _, hmap, hCC⟩ := hyC hy
    have ht := (realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular I hclass μ hreg).1
    have ht' : IsToralLieSubalgebra ((adjointCentralizer (K := ℝ) (show F(a) from y)).map (F(a)).incl) :=
      hmap ▸ ht
    have hCC' : (((adjointCentralizer (K := ℝ) (show F(a) from y)).map (F(a)).incl).complexification
        ).IsCartanSubalgebra := hmap ▸ hCC
    exact fderiv_exponentialSliceDensityPotential_eq_zero_of_commonCartan I (a := a) (s := y)
      hclass ha L hsemi ht' hCC' hσ hpos hyU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hreg
  let S : Set Fixed(a) := Metric.ball 0 r
  let T : Set Fixed(a) := {y | LieAlgebra.IsRegular ℝ (show F(a) from y)}
  have hT : Dense T := dense_fixedLieRegular I a
  have hSU : S ⊆ U := fun _ hy => (hball hy).1
  have hDZ (y : Fixed(a)) (hy : y ∈ S) : fderiv ℝ V y = 0 := by
    have hdV : ContDiffAt ℝ 1 V y := (hV.contDiffAt (U.isOpen.mem_nhds (hSU hy))).of_le (by simp)
    have hc : ContinuousAt (fderiv ℝ V) y := (hdV.fderiv_right (m := 0) (by simp)).continuousAt
    have hy' : y ∈ closure (S ∩ T) := hT.open_subset_closure_inter Metric.isOpen_ball hy
    exact hc.continuousWithinAt.eq_const_of_mem_closure hy' fun z hz => (hball hz.1).2 hz.2
  have h0 : (0 : Fixed(a)) ∈ S := Metric.mem_ball_self hr
  have heq : S.EqOn V (fun _ => V 0) := Metric.isOpen_ball.eqOn_of_fderiv_eq
    (convex_ball (0 : Fixed(a)) r).isPreconnected
    ((hV.differentiableOn (by simp)).mono hSU) (differentiableOn_const _)
    (fun y hy => (hDZ y hy).trans (by simp)) h0 rfl
  have hS₀ : ∀ᶠ y : Fixed(a) in 𝓝 0, y ∈ S := Metric.ball_mem_nhds 0 hr
  exact hS₀.mono heq

end Langlands.Archimedean
