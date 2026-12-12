import Langlands.Analysis.SmoothCartesianSection
import Langlands.Analysis.SmoothCartesianTranslation
import Langlands.Representation.Archimedean.CartanRadialPart
import Langlands.Representation.RealReductive.CartanRadialEigenfunction

/-! # The radial equations on a regular Cartan chamber -/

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

/-- The root eigenvalues along the slice with initial eigenvalues `a`. -/
def cartanSliceTwist (e : Fℂ ≃ₗ[ℂ] H) (a : Fin B.n → ℂ) (x : F) (i : Fin B.n) : ℂ :=
  a i * Complex.exp (weightForm (weightSpace_ne_bot_of_mem (B.mem i) (B.b.ne_zero i))
    (e (1 ⊗ₜ[ℝ] x)))

/-- The Cartan denominator as a function in a single translated chart. -/
def cartanChamberDenominator (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) (x : F) : ℂ :=
  Complex.exp (ρ (e (1 ⊗ₜ[ℝ] x))) *
    ∏ i : B.NegativeLetterIndex, (1 - cartanSliceTwist B e a x i)

omit [T2Space G] in
theorem contDiff_cartanChamberDenominator (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) : ContDiff ℝ ∞ (cartanChamberDenominator B ρ e a) := by
  have hexp (L : Fℂ →ₗ[ℂ] ℂ) : ContDiff ℝ ∞ (fun x => Complex.exp (L (1 ⊗ₜ[ℝ] x))) :=
    ((L.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ F 1)).toContinuousLinearMap.contDiff.cexp
  exact (hexp (ρ.comp e.toLinearMap)).mul (contDiff_prod fun i _ =>
    contDiff_const.sub (contDiff_const.mul (hexp (cartanSliceRootForm B e i))))

omit [T2Space G] in
private theorem recenter_chamberDenominator (ρ : H →ₗ[ℂ] ℂ) (e : Fℂ ≃ₗ[ℂ] H)
    (a : Fin B.n → ℂ) (x : F) :
    recenter x (ofFunction (cartanChamberDenominator B ρ e a)
      (contDiff_cartanChamberDenominator B ρ e a).contDiffAt) =
    Complex.exp (ρ (e (1 ⊗ₜ[ℝ] x))) • cartanSliceDenominator B ρ e (cartanSliceTwist B e a x) := by
  rw [recenter_ofFunction]
  have hr : ContDiff ℝ ∞ (fun y => Complex.exp (ρ (e (1 ⊗ₜ[ℝ] x))) *
      cartanChamberDenominator B ρ e (cartanSliceTwist B e a x) y) :=
    contDiff_const.mul (contDiff_cartanChamberDenominator B ρ e (cartanSliceTwist B e a x))
  change ofFunction (fun y => cartanChamberDenominator B ρ e a (x + y)) _ =
    ofFunction (fun y => Complex.exp (ρ (e (1 ⊗ₜ[ℝ] x))) *
      cartanChamberDenominator B ρ e (cartanSliceTwist B e a x) y) hr.contDiffAt
  apply ofFunction_eq_iff.mpr
  refine Eventually.of_forall fun y => ?_
  simp only [cartanChamberDenominator, cartanSliceTwist, TensorProduct.tmul_add, map_add,
    Complex.exp_add, mul_assoc]

/-- In fixed Cartan coordinates, the radial identity holds at any point with the
specified regular adjoint eigenvalues. -/
theorem rightEnvelopingSliceEvaluation_center_mul_denominator_at
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (ρ : H →ₗ[ℂ] ℂ)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) (x : F)
    (ha : ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0)
    (hAdH : ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
    (hAd : ∀ i, complexGroupAdjoint I (b * χ x) (B.b i) = cartanSliceTwist B e a x i • B.b i)
    (f : Test) (hf : IsConjugationInvariantNear (f : G → ℂ) (b * χ x)) (z : Z) :
    let Q := rightEnvelopingSliceEvaluation (fun y => b * χ y) (contMDiff_const.mul hχ) x f
    let D := ofFunction (cartanChamberDenominator B ρ e a)
      (contDiff_cartanChamberDenominator B ρ e a).contDiffAt
    eval x (D * Q z.val) =
      eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z) (D * Q 1)) := by
  dsimp only
  let Q := rightEnvelopingSliceEvaluation (fun y => b * χ y) (contMDiff_const.mul hχ) x f
  let Q₀ := rightEnvelopingSliceEvaluation (fun y => (b * χ x) * χ y) (contMDiff_const.mul hχ) 0 f
  let D := ofFunction (cartanChamberDenominator B ρ e a)
    ((contDiff_cartanChamberDenominator B ρ e a).contDiffAt (x := x))
  let D₀ := cartanSliceDenominator B ρ e (cartanSliceTwist B e a x)
  let c := Complex.exp (ρ (e (1 ⊗ₜ[ℝ] x)))
  have hQ (u : U) : recenter x (Q u) = Q₀ u := by
    dsimp only [Q, Q₀, rightEnvelopingSliceEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
    rw [recenter_ofFunction]
    exact ofFunction_eq_iff.mpr (Eventually.of_forall fun y => by
      simp only [Function.comp_apply, hadd, mul_assoc])
  have hD : recenter x D = c • D₀ := recenter_chamberDenominator B ρ e a x
  have hDQ (u : U) : recenter x (D * Q u) = c • (D₀ * Q₀ u) := by
    rw [map_mul, hD, hQ, smul_mul_assoc]
  have hbase : eval 0 (D₀ * Q₀ z.val) =
      eval 0 (symmetricDifferential 0 (cartanRadialSymbol B ρ e z) (D₀ * Q₀ 1)) :=
    rightEnvelopingSliceEvaluation_center_mul_denominator B hC hX ρ χ hχ h₀ hadd e he
      (b * χ x) (cartanSliceTwist B e a x) ha hAdH hAd f hf z
  change eval x (D * Q z.val) =
    eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z) (D * Q 1))
  rw [← eval_recenter x (D * Q z.val), ← eval_recenter x (symmetricDifferential x _ _),
    recenter_symmetricDifferential, hDQ, hDQ, map_smul, map_smul, map_smul, hbase]

/-- On a regular chamber, local central eigenfunction representatives give an
exponential expansion for the character multiplied by the Cartan denominator. -/
theorem exists_sum_exp_of_cartanRadialEquations
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (ρ : H →ₗ[ℂ] ℂ)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) {V : Set F} (hV : IsOpen V) (hconn : IsPreconnected V)
    (ha : ∀ x ∈ V, ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0)
    (hAdH : ∀ x ∈ V, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
    (hAd : ∀ x ∈ V, ∀ i,
      complexGroupAdjoint I (b * χ x) (B.b i) = cartanSliceTwist B e a x i • B.b i)
    {W : Type*} [Fintype W] [Group W] (action : W →* S ≃ₐ[ℂ] S)
    (ξ : S →ₐ[ℂ] ℂ) (rates : W → F →L[ℝ] ℂ) (hrates : Function.Injective rates)
    (hweight : ∀ j v, ξ (action j (SymmetricAlgebra.ι ℂ Fℂ (1 ⊗ₜ[ℝ] v))) = rates j v)
    (hsymbols : ∀ p : S, (∀ j, action j p = p) → ∃ z : Z, cartanRadialSymbol B ρ e z = p)
    (Θ : G → ℂ)
    (hLocal : ∀ x ∈ V, ∃ f : Test,
      (f : G → ℂ) =ᶠ[𝓝 (b * χ x)] Θ ∧
      IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
      ∀ z : Z, rightEnvelopingEvaluation (b * χ x) f z.val =
        ξ (cartanRadialSymbol B ρ e z) * (f : G → ℂ) (b * χ x)) :
    ∃ c : W → ℂ, Set.EqOn (fun x => cartanChamberDenominator B ρ e a x * Θ (b * χ x))
      (fun x => ∑ j, c j * Complex.exp (rates j x)) V := by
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
  have heigen (p : S) (hp : ∀ j, action j p = p) : p • m = ξ p • m := by
    obtain ⟨z, rfl⟩ := hsymbols p hp
    apply eq_of_eqOn_sectionEvaluation hV
    intro x hx
    rw [sectionEvaluation_smul hV _ m hx, map_smul]
    change eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z)
      (ofFunction num (hnum.contDiffAt (hV.mem_nhds hx)))) =
        ξ (cartanRadialSymbol B ρ e z) * sectionEvaluation hV m x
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
    have hrad : eval x (D * Q z.val) =
        eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z) (D * Q 1)) :=
      rightEnvelopingSliceEvaluation_center_mul_denominator_at B hC hX ρ χ hχ h₀ hadd
        e he b a x (ha x hx) (hAdH x hx) (hAd x hx) f hinv z
    rw [← hG, ← hrad, map_mul]
    change cartanChamberDenominator B ρ e a x * rightEnvelopingEvaluation (s x) f z.val =
      ξ (cartanRadialSymbol B ρ e z) * num x
    rw [hcentral z, hf.eq_of_nhds]
    exact mul_left_comm _ _ _
  let symbol (v : F) := SymmetricAlgebra.ι ℂ Fℂ (1 ⊗ₜ[ℝ] v)
  have hdir : RealReductive.IsCartanDirectionalAction V (sectionEvaluation hV) symbol :=
    fun g x hx => ⟨(contDiffAt_sectionEvaluation hV g hx).differentiableAt (by simp),
      fderiv_sectionEvaluation hV g hx⟩
  obtain ⟨c, hc⟩ := RealReductive.exists_sum_exp_of_invariant_radial_eigen action ξ rates hrates
    m heigen hV hconn (sectionEvaluation hV) symbol hdir hweight
  exact ⟨c, fun x hx => (hm hx).symm.trans (hc hx)⟩

end Langlands.Archimedean
