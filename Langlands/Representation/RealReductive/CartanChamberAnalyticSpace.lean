import Langlands.Representation.RealReductive.CartanRadialAnalyticSpace
import Langlands.Representation.Archimedean.CartanRadialChamber
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Analytic solutions on segments in regular Cartan chambers -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra SmoothCartesianGerm
open scoped Langlands.Analysis.SmoothCartesianGerm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "S" => SymmetricAlgebra ℂ Fℂ
local notation "Test" => ManifoldTestFunction I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

/-- The central equations control every twist and every base point by one finite-dimensional
space of real analytic functions, even when the infinitesimal character is singular. -/
theorem exists_analyticSpace_of_cartanRadialEquations
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (ρ : H →ₗ[ℂ] ℂ)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    {W : Type*} [Fintype W] [Group W] (action : W →* S ≃ₐ[ℂ] S)
    (hsymbols : ∀ p : S, (∀ j, action j p = p) → ∃ z : Z, cartanRadialSymbol B ρ e z = p)
    (ξ : Z → ℂ) :
    ∃ T : Submodule ℂ (F → ℂ), FiniteDimensional ℂ T ∧
      (∀ f ∈ T, AnalyticOnNhd ℝ f Set.univ) ∧
      ∀ (b : G) (a : Fin B.n → ℂ) {V : Set F} (_hV : IsOpen V)
        (_ha : ∀ x ∈ V, ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0)
        (_hAdH : ∀ x ∈ V, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
        (_hAd : ∀ x ∈ V, ∀ i,
          complexGroupAdjoint I (b * χ x) (B.b i) = cartanSliceTwist B e a x i • B.b i)
        (Θ : G → ℂ)
        (_hLocal : ∀ x ∈ V, ∃ f : Test,
          (f : G → ℂ) =ᶠ[𝓝 (b * χ x)] Θ ∧
          IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
          ∀ z : Z, rightEnvelopingEvaluation (b * χ x) f z.val =
            ξ z * (f : G → ℂ) (b * χ x)),
      ∃ f ∈ T, ∀ x : F, (∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ V) →
        f x = cartanChamberDenominator B ρ e a x * Θ (b * χ x) := by
  classical
  choose! z hz using hsymbols
  let η (p : S) := ξ (z p)
  let iso := SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ Fℂ)
  let : Algebra.FiniteType ℂ S := Algebra.FiniteType.of_surjective iso.symm.toAlgHom iso.symm.surjective
  let symbol : F →ₗ[ℝ] S := ((SymmetricAlgebra.ι ℂ Fℂ).restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ F 1)
  obtain ⟨T, hfd, hana, hsol⟩ := RealReductive.exists_analyticSpace_of_invariant_radial_eigen
    action η symbol
  refine ⟨T, hfd, hana, ?_⟩
  intro b a V hV ha hAdH hAd Θ hLocal
  let s : F → G := fun x => b * χ x
  have hs : ContMDiff J I ∞ s := contMDiff_const.mul hχ
  have hden := contDiff_cartanChamberDenominator B ρ e a
  have hsmooth (f : Test) : ContDiff ℝ ∞ (fun x => (f : G → ℂ) (s x)) :=
    contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)
  let num : F → ℂ := fun x => cartanChamberDenominator B ρ e a x * Θ (s x)
  have hnum : ContDiffOn ℝ ∞ num V := by
    intro x hx
    obtain ⟨f, hf, _, _⟩ := hLocal x hx
    apply ContDiffAt.contDiffWithinAt
    apply (hden.mul (hsmooth f)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hf.symm.comp_tendsto (hs.continuous.tendsto x)] with y hy
    exact congrArg (cartanChamberDenominator B ρ e a y * ·) hy
  let m := sectionOfFunction hV num hnum
  have hm := sectionEvaluation_sectionOfFunction hV num hnum
  have heigen (p : S) (hp : ∀ j, action j p = p) : p • m = η p • m := by
    let z₀ := z p
    have heq : cartanRadialSymbol B ρ e z₀ = p := hz p hp
    change p • m = ξ z₀ • m
    rw [← heq]
    apply eq_of_eqOn_sectionEvaluation hV
    intro x hx
    rw [sectionEvaluation_smul hV _ m hx, map_smul]
    change eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z₀)
      (ofFunction num (hnum.contDiffAt (hV.mem_nhds hx)))) =
        ξ z₀ * sectionEvaluation hV m x
    rw [hm hx]
    obtain ⟨f, hf, hinv, hcentral⟩ := hLocal x hx
    let Q := rightEnvelopingSliceEvaluation s hs x f
    let D := ofFunction (cartanChamberDenominator B ρ e a) (hden.contDiffAt (x := x))
    have hQ : Q 1 = ofFunction (fun y => (f : G → ℂ) (s y)) (hsmooth f).contDiffAt := by
      dsimp only [Q, rightEnvelopingSliceEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
      apply ofFunction_eq_iff.mpr
      rw [map_one, Module.End.one_apply]
      exact EventuallyEq.rfl
    have hG : D * Q 1 = ofFunction num (hnum.contDiffAt (hV.mem_nhds hx)) := by
      rw [hQ]
      change ofFunction _ ((hden.contDiffAt (x := x)).mul (hsmooth f).contDiffAt) = _
      apply ofFunction_eq_iff.mpr
      filter_upwards [hf.comp_tendsto (hs.continuous.tendsto x)] with y hy
      exact congrArg (cartanChamberDenominator B ρ e a y * ·) hy
    have hrad : eval x (D * Q z₀.val) =
        eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z₀) (D * Q 1)) :=
      rightEnvelopingSliceEvaluation_center_mul_denominator_at B hC hX ρ χ hχ h₀ hadd
        e he b a x (ha x hx) (hAdH x hx) (hAd x hx) f hinv z₀
    rw [← hG, ← hrad, map_mul]
    change cartanChamberDenominator B ρ e a x * rightEnvelopingEvaluation (s x) f z₀.val =
      ξ z₀ * num x
    rw [hcentral z₀, hf.eq_of_nhds]
    exact mul_left_comm _ _ _
  have hdir : RealReductive.IsCartanDirectionalAction V (sectionEvaluation hV) symbol :=
    fun g x hx => ⟨(contDiffAt_sectionEvaluation hV g hx).differentiableAt (by simp),
      fderiv_sectionEvaluation hV g hx⟩
  obtain ⟨f, hf, heval⟩ := hsol m heigen V (sectionEvaluation hV) hdir
  refine ⟨f, hf, fun x hx => (heval x hx).trans (hm ?_)⟩
  simpa using hx 1 (by simp)

end Langlands.Archimedean
