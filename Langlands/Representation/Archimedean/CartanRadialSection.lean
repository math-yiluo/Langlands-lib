import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter
import Langlands.Representation.Archimedean.CartanRadialChamber
import Langlands.Representation.Archimedean.CartanRadialRoundTrip

/-! # The radial action of the centre on smooth Cartan numerators -/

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
local notation "Test" => ManifoldTestFunction I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

open Langlands.RealReductive

omit [T2Space G] [FiniteDimensional ℝ F] in
/-- The primary projector polynomial can be formed before taking radial symbols. -/
theorem cartanRadialSymbol_primaryProjector
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H)
    (e : Fℂ ≃ₗ[ℂ] H) (n : ℕ) (z : Z) :
    cartanRadialSymbol B (C.rho X) e (cartanPrimaryProjector n z) =
      cartanPrimaryProjector n (cartanRadialSymbol B (C.rho X) e z) := by
  apply symmetricAlgebra_eval_ext
  intro ξ
  obtain ⟨ν, rfl⟩ := e.dualMap.surjective ξ
  change SymmetricAlgebra.lift (ν.comp e.toLinearMap) _ =
    SymmetricAlgebra.lift (ν.comp e.toLinearMap) _
  rw [map_cartanPrimaryProjector, eval_cartanRadialSymbol B hC hX,
    eval_cartanRadialSymbol B hC hX, ← highestWeightParameterCharacter_eq_verma,
    ← highestWeightParameterCharacter_eq_verma, map_cartanPrimaryProjector]

/-- A translated Cartan chart on which the root factors are regular and the
adjoint action has the given eigenvalues. -/
structure IsRegularCartanChart (χ : F → G) (e : Fℂ ≃ₗ[ℂ] H) (b : G)
    (a : Fin B.n → ℂ) (V : Set F) : Prop where
  smooth : ContMDiff J I ∞ χ
  zero : χ 0 = 1
  add : ∀ x y, χ (x + y) = χ x * χ y
  tangent : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ)
  regular : ∀ x ∈ V, ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0
  fixed : ∀ x ∈ V, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h
  eigen : ∀ x ∈ V, ∀ i,
    complexGroupAdjoint I (b * χ x) (B.b i) = cartanSliceTwist B e a x i • B.b i

variable {B}
variable {χ : F → G} {e : (ℂ ⊗[ℝ] F) ≃ₗ[ℂ] H} {b : G} {a : Fin B.n → ℂ} {V : Set F}

namespace IsRegularCartanChart

set_option maxHeartbeats 500000 in
/-- Evaluation of the radial action needs only a local representative for the
section at the point, after multiplication by the denominator. -/
theorem sectionEvaluation_radialSymbol (hc : IsRegularCartanChart B χ e b a V)
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (ρ : H →ₗ[ℂ] ℂ) (hV : IsOpen V)
    (m : smoothSections hV) {x : F} (hx : x ∈ V) (f : Test)
    (hf : ∀ᶠ y in 𝓝 x, cartanChamberDenominator B ρ e a y * (f : G → ℂ) (b * χ y) =
      sectionEvaluation hV m y)
    (hinv : IsConjugationInvariantNear (f : G → ℂ) (b * χ x)) (z : Z) :
    sectionEvaluation hV (cartanRadialSymbol B ρ e z • m) x =
      cartanChamberDenominator B ρ e a x * rightEnvelopingEvaluation (b * χ x) f z.val := by
  let s : F → G := fun y => b * χ y
  have hs : ContMDiff J I ∞ s := contMDiff_const.mul hc.smooth
  have hden := contDiff_cartanChamberDenominator B ρ e a
  have hsmooth : ContDiff ℝ ∞ (fun y => (f : G → ℂ) (s y)) :=
    contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)
  let Q := rightEnvelopingSliceEvaluation s hs x f
  let D := ofFunction (cartanChamberDenominator B ρ e a) (hden.contDiffAt (x := x))
  have hQ : Q 1 = ofFunction (fun y => (f : G → ℂ) (s y)) hsmooth.contDiffAt := by
    dsimp only [Q, rightEnvelopingSliceEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
    apply ofFunction_eq_iff.mpr
    rw [map_one, Module.End.one_apply]
    exact EventuallyEq.rfl
  have hG : D * Q 1 = m.val ⟨x, hx⟩ := by
    have hdiff : ContDiffOn ℝ ∞ (sectionEvaluation hV m) V := fun y hy =>
      (contDiffAt_sectionEvaluation hV m hy).contDiffWithinAt
    have hm : m = sectionOfFunction hV (sectionEvaluation hV m) hdiff :=
      eq_of_eqOn_sectionEvaluation hV (sectionEvaluation_sectionOfFunction hV _ hdiff).symm
    rw [hQ, hm]
    change ofFunction _ ((hden.contDiffAt (x := x)).mul hsmooth.contDiffAt) =
      ofFunction (sectionEvaluation hV m) (hdiff.contDiffAt (hV.mem_nhds hx))
    exact ofFunction_eq_iff.mpr hf
  have hrad : eval x (D * Q z.val) =
      eval x (symmetricDifferential x (cartanRadialSymbol B ρ e z) (D * Q 1)) :=
    rightEnvelopingSliceEvaluation_center_mul_denominator_at B hC hX ρ χ hc.smooth hc.zero hc.add
      e hc.tangent b a x (hc.regular x hx) (hc.fixed x hx) (hc.eigen x hx) f hinv z
  rw [sectionEvaluation_smul hV _ m hx, ← hG, ← hrad, map_mul]
  rfl

/-- The normalized restriction of a local central eigenfunction satisfies the
invariant eigenvalue equations, including at a singular parameter. -/
theorem exists_invariant_numerator (hc : IsRegularCartanChart B χ e b a V)
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H) (hV : IsOpen V)
    (Λ : H →ₗ[ℂ] ℂ) (Θ : G → ℂ)
    (hLocal : ∀ x ∈ V, ∃ f : Test,
      (f : G → ℂ) =ᶠ[𝓝 (b * χ x)] Θ ∧
      IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
      ∀ z : Z, rightEnvelopingEvaluation (b * χ x) f z.val =
        highestWeightParameterCharacter hC Λ z * (f : G → ℂ) (b * χ x)) :
    ∃ m : smoothSections hV, (∀ x ∈ V, sectionEvaluation hV m x =
      cartanChamberDenominator B (C.rho X) e a x * Θ (b * χ x)) ∧
      IsInvariantCartanEigenvector (cartanSliceWeylAction e)
        (SymmetricAlgebra.lift (e.dualMap Λ)) m := by
  let s : F → G := fun x => b * χ x
  have hs : ContMDiff J I ∞ s := contMDiff_const.mul hc.smooth
  let D := cartanChamberDenominator B (C.rho X) e a
  have hden := contDiff_cartanChamberDenominator B (C.rho X) e a
  let num : F → ℂ := fun x => D x * Θ (s x)
  have hnum : ContDiffOn ℝ ∞ num V := by
    intro x hx
    obtain ⟨f, hf, _, _⟩ := hLocal x hx
    have hsmooth : ContDiff ℝ ∞ (fun y => (f : G → ℂ) (s y)) :=
      contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)
    apply ContDiffAt.contDiffWithinAt
    apply (hden.mul hsmooth).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hf.symm.comp_tendsto (hs.continuous.tendsto x)] with y hy
    exact congrArg (D y * ·) hy
  let m := sectionOfFunction hV num hnum
  have hm := sectionEvaluation_sectionOfFunction hV num hnum
  refine ⟨m, fun _ hx => hm hx, ?_⟩
  intro p hp
  obtain ⟨z, rfl⟩ := exists_cartanRadialSymbol_of_weylInvariant hC hX B C e p hp
  apply eq_of_eqOn_sectionEvaluation hV
  intro x hx
  obtain ⟨f, hf, hinv, hcentral⟩ := hLocal x hx
  have hg : ∀ᶠ y in 𝓝 x, D y * (f : G → ℂ) (s y) = sectionEvaluation hV m y := by
    filter_upwards [hf.comp_tendsto (hs.continuous.tendsto x), hV.mem_nhds hx] with y hy hyV
    exact (congrArg (D y * ·) hy).trans (hm hyV).symm
  rw [hc.sectionEvaluation_radialSymbol hC hX _ hV m hx f hg hinv z, hcentral, map_smul]
  change D x * _ = SymmetricAlgebra.lift (Λ.comp e.toLinearMap)
    (cartanRadialSymbol B (C.rho X) e z) * sectionEvaluation hV m x
  rw [eval_cartanRadialSymbol B hC hX, ← highestWeightParameterCharacter_eq_verma,
    ← hg.self_of_nhds]
  exact mul_left_comm _ _ _

/-- The radial translation is evaluated by the central projector polynomial
on a local representative of the product with the finite character. -/
theorem sectionEvaluation_radialTranslation (hc : IsRegularCartanChart B χ e b a V)
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H) (hV : IsOpen V)
    (m : smoothSections hV) {K : Type*} [Fintype K] (μ : K → H →ₗ[ℂ] ℂ) (c : K → ℂ)
    {x : F} (hx : x ∈ V) (f : Test)
    (hf : ∀ᶠ y in 𝓝 x, cartanChamberDenominator B (C.rho X) e a y * (f : G → ℂ) (b * χ y) =
      sectionEvaluation hV m y * ∑ i, c i * Complex.exp (μ i (e (1 ⊗ₜ[ℝ] y))))
    (hinv : IsConjugationInvariantNear (f : G → ℂ) (b * χ x)) (n : ℕ) (z : Z) :
    sectionEvaluation hV (cartanRadialTranslation hV e μ n c (cartanRadialSymbol B (C.rho X) e z) m) x =
      cartanChamberDenominator B (C.rho X) e a x *
        rightEnvelopingEvaluation (b * χ x) f (cartanPrimaryProjector n z).val := by
  unfold cartanRadialTranslation cartanPrimaryTranslation
  rw [← cartanRadialSymbol_primaryProjector B hC hX C]
  refine hc.sectionEvaluation_radialSymbol hC hX _ hV _ hx f ?_ hinv _
  filter_upwards [hf, hV.mem_nhds hx] with y hy hyV
  rw [hy, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, sectionEvaluation_sectionExponential hV _ m hyV]
  change _ = c i * (Complex.exp (μ i (e (1 ⊗ₜ[ℝ] y))) * sectionEvaluation hV m y)
  ring

end IsRegularCartanChart

end Langlands.Archimedean
