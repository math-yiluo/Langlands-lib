import Langlands.Analysis.HalfLineFiniteQuotient
import Langlands.Algebra.RankOneMatrixCoinvariantSpectrum
import Langlands.Shimura.Unitary.HarrisBallCoefficientDifferential
import Langlands.Shimura.Unitary.HarrisBallRadialIntegrability

/-! # Square integrability of radial coefficients from the split spectrum -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis
open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.UniversalEnveloping (lieActionSpan)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V]

local notation "m" => (r + 1 : ℕ)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "unitaryInclusion" => harrisUnitaryLieInclusion (r + 2) I
local notation "realForm" => harrisUnitaryLieRealForm (r + 2) I d
local notation "ray" => volume.restrict (Ioi (1 : ℝ))

variable (U : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hU : ∀ (g : HarrisUnitaryGroup (r + 2) I d) (x y : E),
    inner ℂ (U g x) (U g y) = inner ℂ x y)
  (hd : ∀ (Y : HarrisUnitaryLieModel (r + 2) I d) (x : V),
    HasDerivAt (fun s : ℝ => U (harrisUnitaryExp (r + 2) I d (s • Y)) (j x))
      (j (π (harrisUnitaryLieInclusion (r + 2) I
        ((harrisUnitaryLieRealForm (r + 2) I d).incl Y)) x)) 0)

local notation "coeff" => harrisBallCoefficient U j
local notation "π₀" => LieHom.toLinearMap (π.comp unitaryInclusion)
local notation "πW" => π.comp (harrisWittLie d r)
local notation "N" => positiveCoinvariantSpan (πW)

/-- Multiply the boost coefficient by `exp ((r+1)*t)` and keep its linear vector
as the argument of a linear map. -/
def harrisBallNormalizedCoefficientMap (y : V) : V →ₗ[ℂ] ℝ → ℂ where
  toFun x := exponentialDamp (-(m : ℝ)) (fun t => coeff t x y)
  map_add' x x' := by
    funext t
    simp [exponentialDamp, harrisBallCoefficient, inner_add_right, mul_add]
  map_smul' c x := by
    funext t
    simp [exponentialDamp, harrisBallCoefficient, inner_smul_right, smul_eq_mul, mul_left_comm]

private theorem harrisUnitaryLieInclusion_split :
    unitaryInclusion ((realForm).incl (harrisBallSplitGenerator I d r)) =
      harrisWittLie d r (splitElement a b) := by
  apply HarrisLieAlgebra.ext
  · rfl
  · exact harrisBallSplitGenerator_eq_wittLie

include hU hd in
private theorem hasDerivAt_coefficient_split (t : ℝ) (x y : V) :
    HasDerivAt (fun s => coeff s x y) (-coeff t (πW (splitElement a b) x) y) t := by
  have h := hasDerivAt_harrisBallCoefficient U j π₀ hU hd t x y
  change HasDerivAt (fun s => coeff s x y)
    (-coeff t (π (unitaryInclusion ((realForm).incl (harrisBallSplitGenerator I d r))) x) y) t at h
  rwa [harrisUnitaryLieInclusion_split] at h

include hU hd in
private theorem hasDerivAt_normalizedCoefficient (t : ℝ) (x y : V) :
    HasDerivAt (harrisBallNormalizedCoefficientMap U j y x)
      ((m : ℂ) * harrisBallNormalizedCoefficientMap U j y x t -
        harrisBallNormalizedCoefficientMap U j y (πW (splitElement a b) x) t) t := by
  have he : HasDerivAt (fun s : ℝ => (Real.exp ((m : ℝ) * s) : ℂ))
      ((m : ℂ) * (Real.exp ((m : ℝ) * t) : ℂ)) t := by
    have h := ((hasDerivAt_id t).const_mul (m : ℝ)).exp
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  have h := he.mul (hasDerivAt_coefficient_split U j π hU hd t x y)
  have hnorm (z : V) : harrisBallNormalizedCoefficientMap U j y z =
      fun s => (Real.exp ((m : ℝ) * s) : ℂ) * coeff s z y := by
    funext s
    change (Real.exp (-(-(m : ℝ)) * s) : ℂ) * coeff s z y = _
    rw [neg_neg]
  rw [hnorm x, hnorm (πW (splitElement a b) x)]
  convert h using 1
  ring

include hU hd in
private theorem positiveCoinvariantSpan_le_normalizedCoefficientL2
    (htemp : ∀ x y, IsHarrisBallRadiallyTempered m (fun t => coeff t x y)) (y : V) :
    N ≤ halfLineL2Submodule.comap (harrisBallNormalizedCoefficientMap U j y) := by
  let S := halfLineL2Submodule.comap (harrisBallNormalizedCoefficientMap U j y)
  unfold positiveCoinvariantSpan lieActionSpan
  refine iSup_le fun Y => ?_
  rintro _ ⟨x, rfl⟩
  change πW (Y : Mat) x ∈ S
  have hsingle (i l : Fin (r + 2)) :
      πW (Matrix.single i l ((Y : Mat) i l)) x ∈ S := by
    by_cases hpos : weight a b l < weight a b i
    · let z := (Y : Mat) i l
      let X := HarrisUnitaryLieAlgebra.mk (harrisWittLie d r (Matrix.single i l z)).matrices
      let F := realForm
      let y' := π₀ (F.incl (F.re X) - Complex.I • F.incl (F.im X)) y
      let k : ℝ := (weight a b i : ℝ) - (weight a b l : ℝ)
      have hk : 0 < k := sub_pos.mpr (by exact_mod_cast hpos)
      have hkey (t : ℝ) : coeff t (πW (Matrix.single i l z) x) y =
          -(Real.exp (-t * k) : ℂ) * coeff t x y' :=
        harrisBallCoefficient_witt_single U j π₀ hU hd t i l z x y
      have hcont : Continuous (fun t => coeff t x y') :=
        continuous_iff_continuousAt.mpr fun t =>
          (hasDerivAt_coefficient_split U j π hU hd t x y').continuousAt
      have h := (memLp_two_exponentialDamp_sub_of_radiallyTempered (Nat.succ_pos r)
        hcont (htemp x y') hk).neg
      change MemLp (harrisBallNormalizedCoefficientMap U j y (πW (Matrix.single i l z) x)) 2 ray
      have heq : harrisBallNormalizedCoefficientMap U j y (πW (Matrix.single i l z) x) =
          -exponentialDamp (k - (m : ℝ)) (fun t => coeff t x y') := by
        funext t
        change exponentialDamp (-(m : ℝ)) (fun t => coeff t (πW (Matrix.single i l z) x) y) t =
          -exponentialDamp (k - (m : ℝ)) (fun t => coeff t x y') t
        simp only [exponentialDamp, hkey, neg_neg, neg_mul, mul_neg]
        congr 1
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3
        ring
      rwa [heq]
    · rw [mem_positive.mp Y.property i l (le_of_not_gt hpos), Matrix.single_zero, map_zero,
        LinearMap.zero_apply]
      exact S.zero_mem
  have hsum : πW (Y : Mat) x = ∑ i, ∑ l, πW (Matrix.single i l ((Y : Mat) i l)) x := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y : Mat)]
    simp only [map_sum, LinearMap.sum_apply]
  rw [hsum]
  exact S.sum_mem fun i _ => S.sum_mem fun l _ => hsingle i l

include hU hd in
/-- Radial temperedness and a gap in the finite split spectrum give square
integrability of each radial coefficient. -/
theorem memLp_two_of_harrisBallRadiallyTempered [FiniteDimensional ℂ (V ⧸ N)]
    (htemp : ∀ x y, IsHarrisBallRadiallyTempered m (fun t => coeff t x y))
    (hgap : ∀ lam, (positiveCoinvariantSplit (πW)).HasEigenvalue lam → lam.re ≠ (m : ℝ))
    (x y : V) : MemLp (fun t => coeff t x y) 2 (harrisBallRadialMeasure m) := by
  have hcont (x y : V) : Continuous (fun t => coeff t x y) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_coefficient_split U j π hU hd t x y).continuousAt
  apply (memLp_two_harrisBallRadialMeasure_iff (Nat.succ_pos r) (hcont x y)).mpr
  refine memLp_two_of_finiteDimensional_quotient (harrisBallNormalizedCoefficientMap U j y)
    (πW (splitElement a b)) (N).mkQ (positiveCoinvariantSplit (πW)) (m : ℝ)
    (N).mkQ_surjective (fun z => (positiveCoinvariantSplit_mkQ (πW) z).symm)
    (fun z hz => ?_) (fun z t => hasDerivAt_normalizedCoefficient U j π hU hd t z y)
    hgap (fun z => exists_norm_exponentialDamp_le_exp (Nat.succ_pos r) (hcont z y) (htemp z y)) x
  exact positiveCoinvariantSpan_le_normalizedCoefficientL2 U j π hU hd htemp y
    ((Submodule.Quotient.mk_eq_zero N).mp hz)

end Langlands.Shimura
