import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTraceEquations
import Langlands.Representation.RealReductive.UnitaryLieOrbitalGerms

/-!
# Vandermonde-weighted restriction of ambient smooth germs

On regular diagonal parameters, weighted restriction intertwines the
negative-trace Laplacian on invariant representatives and the Euclidean
angle Laplacian. Characteristic multiplication intertwines by restriction
of the characteristic polynomial to the diagonal.
-/

open Filter Function Langlands.Analysis Langlands.Shimura Set
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Idx" => ι × Fin n

open SmoothComplexGerm (ofFun)
open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial
open private coordinateGerm_aeval_val ofFun_finset_sum from
  Langlands.Representation.RealReductive.UnitaryLieOrbitalGerms

/-- Diagonal restriction of an ambient function multiplied by the angular
Vandermonde. -/
def unitaryWeightedCartanRestriction (f : A → ℂ) (θ : Angles) : ℂ :=
  unitaryLieVandermonde θ * f (torusAngleMap ι n θ)

theorem contDiffAt_unitaryWeightedCartanRestriction {f : A → ℂ} {θ : Angles}
    (hf : ContDiffAt ℝ ∞ f (torusAngleMap ι n θ)) :
    ContDiffAt ℝ ∞ (unitaryWeightedCartanRestriction f) θ :=
  contDiff_lieVandermonde.contDiffAt.mul
    (hf.comp θ (torusAngleMap ι n).toContinuousLinearMap.contDiff.contDiffAt)

/-- Weighted restriction as a linear map from ambient germs at the diagonal
parameter to germs at its angles. -/
def unitaryWeightedCartanGerm (θ : Angles) :
    SmoothComplexGerm (torusAngleMap ι n θ) →ₗ[ℂ] SmoothComplexGerm θ where
  toFun a :=
    ⟨((fun η : Angles => unitaryLieVandermonde η) : Germ (𝓝 θ) ℂ) *
      a.val.compTendsto (torusAngleMap ι n)
        (torusAngleMap ι n).toContinuousLinearMap.continuous.continuousAt, by
      refine SmoothComplexGerm.inductionOn a fun f hf => ?_
      exact ⟨unitaryWeightedCartanRestriction f, contDiffAt_unitaryWeightedCartanRestriction hf,
        rfl⟩⟩
  map_add' a b := by
    refine SmoothComplexGerm.inductionOn a fun f hf =>
      SmoothComplexGerm.inductionOn b fun g hg => ?_
    change ofFun (contDiffAt_unitaryWeightedCartanRestriction (hf.add hg)) =
      ofFun ((contDiffAt_unitaryWeightedCartanRestriction hf).add
        (contDiffAt_unitaryWeightedCartanRestriction hg))
    exact (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Eventually.of_forall fun η => mul_add _ _ _)
  map_smul' c a := by
    refine SmoothComplexGerm.inductionOn a fun f hf => ?_
    have hc : ContDiffAt ℝ ∞ (fun _ : A => c) (torusAngleMap ι n θ) := contDiffAt_const
    have hc' : ContDiffAt ℝ ∞ (fun _ : Angles => c) θ := contDiffAt_const
    change ofFun (contDiffAt_unitaryWeightedCartanRestriction (hc.mul hf)) =
      ofFun (hc'.mul (contDiffAt_unitaryWeightedCartanRestriction hf))
    exact (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Eventually.of_forall fun η => mul_left_comm _ _ _)

@[simp]
theorem unitaryWeightedCartanGerm_ofFun (θ : Angles) {f : A → ℂ}
    (hf : ContDiffAt ℝ ∞ f (torusAngleMap ι n θ)) :
    unitaryWeightedCartanGerm θ (ofFun hf) =
      ofFun (contDiffAt_unitaryWeightedCartanRestriction hf) := rfl

@[simp]
theorem eval_unitaryWeightedCartanGerm (θ : Angles)
    (a : SmoothComplexGerm (torusAngleMap ι n θ)) :
    SmoothComplexGerm.eval θ (unitaryWeightedCartanGerm θ a) =
      unitaryLieVandermonde θ * SmoothComplexGerm.eval (torusAngleMap ι n θ) a :=
  SmoothComplexGerm.inductionOn a fun _ _ => rfl

private theorem contDiffAt_unitaryAngleLaplacian {f : Angles → ℂ} {θ : Angles}
    (hf : ContDiffAt ℝ ∞ f θ) :
    ContDiffAt ℝ ∞ (unitaryAngleLaplacian f) θ := by
  have hD : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 f) θ := hf.iteratedFDeriv_right (by simp)
  exact ContDiffAt.sum fun k _ => by
    let L : (Angles [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ _ _ (fun _ => (Pi.single k 1 : Angles))
    exact L.contDiff.contDiffAt.comp θ hD

private theorem coordinateGermLaplacian_ofFun {f : Angles → ℂ} {θ : Angles}
    (hf : ContDiffAt ℝ ∞ f θ) :
    coordinateGermLaplacian θ (ofFun hf) = ofFun (contDiffAt_unitaryAngleLaplacian hf) := by
  let e (k : Idx) : Angles := Pi.single k 1
  let f₂ (k : Idx) (η : Angles) := fderiv ℝ (fun z => fderiv ℝ f z (e k)) η (e k)
  have hs (k : Idx) : ContDiffAt ℝ ∞ (f₂ k) θ :=
    SmoothComplexGerm.contDiffAt_directionalDerivative
      (SmoothComplexGerm.contDiffAt_directionalDerivative hf (e k)) (e k)
  have hterm (k : Idx) : (coordinateGermDerivative θ k ^ 2) (ofFun hf) = ofFun (hs k) := by
    rw [pow_two, Module.End.mul_apply]
    let b (k : Idx) : Angles := by
      letI : DecidableEq Idx := Classical.decEq Idx
      exact Pi.single k 1
    have hb : b k = e k := by
      funext a
      by_cases h : a = k <;> simp [b, e, h]
    have hd : coordinateGermDerivative θ k =
        (SmoothComplexGerm.directionalDerivative θ (e k)).toLinearMap :=
      congrArg (fun v => (SmoothComplexGerm.directionalDerivative θ v).toLinearMap) hb
    rw [hd]
    rfl
  simp only [coordinateGermLaplacian, LinearMap.sum_apply, hterm]
  rw [← ofFun_finset_sum hs]
  apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
  have h₂ : ∀ᶠ η in 𝓝 θ, ContDiffAt ℝ 2 f η :=
    (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [h₂] with η hη
  change (∑ k : Idx, f₂ k η) = unitaryAngleLaplacian f η
  refine Finset.sum_congr rfl fun k _ => ?_
  have hD := hη.differentiableAt_iteratedFDeriv (by norm_num : (1 : ℕ∞ω) < 2)
  have h := hD.iteratedFDeriv_succ_apply_left' (m := fun _ => e k)
  simp only [Fin.tail, iteratedFDeriv_one_apply] at h
  exact h.symm

/-- The quadratic radial identity holds on weighted germs of invariant
functions smooth on an open set containing the regular diagonal point. -/
theorem coordinateGermLaplacian_unitaryWeightedCartanGerm
    {f : A → ℂ} {U : Set A} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    {θ : Angles} (hθ : ∀ i, Injective fun k => θ (i, k)) (hY : torusAngleMap ι n θ ∈ U) :
    let h := hf.contDiffAt (hU.mem_nhds hY)
    coordinateGermLaplacian θ (unitaryWeightedCartanGerm θ (ofFun h)) =
      unitaryWeightedCartanGerm θ (unitaryLieTraceLaplacianGerm p (torusAngleMap ι n θ) (ofFun h)) := by
  dsimp only
  rw [unitaryLieTraceLaplacianGerm_ofFun, unitaryWeightedCartanGerm_ofFun,
    unitaryWeightedCartanGerm_ofFun, coordinateGermLaplacian_ofFun]
  apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
  let L := (torusAngleMap ι n).toContinuousLinearMap
  have hV : L ⁻¹' U ∈ 𝓝 θ := (hU.preimage L.continuous).mem_nhds hY
  filter_upwards [eventually_injective_unitaryAngles hθ, hV] with η hη hA
  exact unitaryAngleLaplacian_weightedInvariant hinv η hη (hf.contDiffAt (hU.mem_nhds hA))

/-- Restriction of characteristic polynomials to the diagonal intertwines
their multiplication operators on the weighted germs. -/
theorem coordinateGermMultiplication_unitaryWeightedCartanGerm
    (θ : Angles) (i : ι) (k : ℕ) (a : SmoothComplexGerm (torusAngleMap ι n θ)) :
    coordinateGermMultiplication θ (unitaryCartanCoeffSymbol i k) (unitaryWeightedCartanGerm θ a) =
      unitaryWeightedCartanGerm θ (unitaryLieCharpolyMultiplierGerm (torusAngleMap ι n θ) i k a) := by
  refine SmoothComplexGerm.inductionOn a fun f hf => ?_
  rw [unitaryLieCharpolyMultiplierGerm_ofFun, unitaryWeightedCartanGerm_ofFun,
    unitaryWeightedCartanGerm_ofFun]
  let P := unitaryCartanCoeffSymbol (n := n) i k
  change MvPolynomial.aeval (coordinateGerm θ) P *
    ofFun (contDiffAt_unitaryWeightedCartanRestriction hf) = _
  apply Subtype.ext
  rw [Subring.coe_mul, coordinateGerm_aeval_val]
  change ((fun η : Angles => MvPolynomial.eval (fun j => (η j : ℂ)) P) : Germ (𝓝 θ) ℂ) *
    (unitaryWeightedCartanRestriction f : Germ (𝓝 θ) ℂ) =
      (unitaryWeightedCartanRestriction (unitaryLieCharpolyCoeff i k * f) : Germ (𝓝 θ) ℂ)
  rw [← Germ.coe_mul]
  refine Germ.coe_eq.mpr (Eventually.of_forall fun η => ?_)
  change MvPolynomial.eval (fun j => (η j : ℂ)) P *
      (unitaryLieVandermonde η * f (torusAngleMap ι n η)) =
    unitaryLieVandermonde η *
      (unitaryLieCharpolyCoeff i k (torusAngleMap ι n η) * f (torusAngleMap ι n η))
  rw [unitaryLieCharpolyCoeff_torusAngleMap]
  dsimp only [P, unitaryCartanCoeffSymbol]
  rw [MvPolynomial.eval_rename]
  exact mul_left_comm _ _ _

end

end Langlands.RealReductive
