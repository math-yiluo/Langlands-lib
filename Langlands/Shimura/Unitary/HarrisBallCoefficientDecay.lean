import Langlands.Analysis.HalfLineExponentialDecay
import Langlands.Shimura.Unitary.HarrisBallCoefficientSquareIntegrability

/-! # Decay of square-integrable coefficients along the Harris ball boost -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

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
local notation "w" => harrisBallNormalizedCoefficientMap U j

/-- The split endomorphism that differentiates coefficients after multiplication
by the square root of the radial exponential weight. -/
def harrisBallNormalizedSplitAction : Module.End ℂ V :=
  (m : ℂ) • 1 - πW (splitElement a b)

local notation "A" => harrisBallNormalizedSplitAction (d := d) (r := r) π

theorem harrisBallNormalizedCoefficientMap_apply (x y : V) (t : ℝ) :
    w y x t = (Real.exp ((m : ℝ) * t) : ℂ) * coeff t x y := by
  change (Real.exp (-(-(m : ℝ)) * t) : ℂ) * coeff t x y = _
  rw [neg_neg]

include hU hd in
theorem hasDerivAt_harrisBallNormalizedCoefficientMap (x y : V) (t : ℝ) :
    HasDerivAt (w y x) (w y (A x) t) t := by
  have hlie :
      unitaryInclusion ((realForm).incl (harrisBallSplitGenerator I d r)) =
        harrisWittLie d r (splitElement a b) := by
    apply HarrisLieAlgebra.ext
    · rfl
    · exact harrisBallSplitGenerator_eq_wittLie
  have hD := hasDerivAt_harrisBallCoefficient U j π₀ hU hd t x y
  change HasDerivAt (fun s => coeff s x y)
    (-coeff t (π (unitaryInclusion ((realForm).incl (harrisBallSplitGenerator I d r))) x) y) t at hD
  rw [hlie] at hD
  have he : HasDerivAt (fun s : ℝ => (Real.exp ((m : ℝ) * s) : ℂ))
      ((m : ℂ) * (Real.exp ((m : ℝ) * t) : ℂ)) t := by
    have h := ((hasDerivAt_id t).const_mul (m : ℝ)).exp
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  have hw (z : V) : w y z = fun s => (Real.exp ((m : ℝ) * s) : ℂ) * coeff s z y :=
    funext (harrisBallNormalizedCoefficientMap_apply U j z y)
  have hA : w y (A x) t = (m : ℂ) * w y x t - w y (πW (splitElement a b) x) t := by
    simp only [harrisBallNormalizedSplitAction, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hA, hw x, hw (πW (splitElement a b) x)]
  convert he.mul hD using 1
  simp only [LieHom.comp_apply]
  ring

include hU hd in
private theorem normalizedCoefficient_decay_on_coinvariant_kernel
    (hbound : ∀ x y, ∃ M ≥ (0 : ℝ), ∀ t ≥ 1, ‖w y x t‖ ≤ M) (y : V) :
    N ≤ halfLineExponentialDecaySubmodule.comap (w y) := by
  let S := halfLineExponentialDecaySubmodule.comap (w y)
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
      obtain ⟨M, hM, hbound⟩ := hbound x y'
      change HasHalfLineExponentialDecay (w y (πW (Matrix.single i l z) x))
      refine ⟨k, hk, M, hM, fun t ht => ?_⟩
      have hEq : ‖w y (πW (Matrix.single i l z) x) t‖ =
          Real.exp (-k * t) * ‖w y' x t‖ := by
        rw [harrisBallNormalizedCoefficientMap_apply, hkey, harrisBallNormalizedCoefficientMap_apply]
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _), neg_mul, mul_comm t k]
        rw [mul_left_comm]
      rw [hEq, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
    · rw [mem_positive.mp Y.property i l (le_of_not_gt hpos), Matrix.single_zero, map_zero,
        LinearMap.zero_apply]
      exact S.zero_mem
  have hsum : πW (Y : Mat) x = ∑ i, ∑ l, πW (Matrix.single i l ((Y : Mat) i l)) x := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y : Mat)]
    simp only [map_sum, LinearMap.sum_apply]
  rw [hsum]
  exact S.sum_mem fun i _ => S.sum_mem fun l _ => hsingle i l

include hU hd in
/-- A square-integrable radial coefficient decays exponentially after
normalization if the image of its split vector in the positive coinvariants
belongs to a finite-dimensional split-invariant subspace. -/
theorem hasHalfLineExponentialDecay_harrisBallNormalizedCoefficientMap_of_splitSubmodule
    (S : Submodule ℂ (V ⧸ N)) [FiniteDimensional ℂ S]
    (hS : Set.MapsTo (positiveCoinvariantSplit (πW)) S S)
    (h₂ : ∀ x y, MemLp (fun t => coeff t x y) 2 (harrisBallRadialMeasure m))
    (x y : V) (hx : (N).mkQ x ∈ S) : HasHalfLineExponentialDecay (w y x) := by
  have hD (x y : V) (t : ℝ) : HasDerivAt (w y x) (w y (A x) t) t :=
    hasDerivAt_harrisBallNormalizedCoefficientMap U j π hU hd x y t
  have hcont (x y : V) : Continuous (w y x) :=
    continuous_iff_continuousAt.mpr fun t => (hD x y t).continuousAt
  have h₂w (x y : V) : MemLp (w y x) 2 ray := by
    have hc : Continuous (fun t => coeff t x y) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_harrisBallCoefficient U j π₀ hU hd t x y).continuousAt
    exact (memLp_two_harrisBallRadialMeasure_iff (Nat.succ_pos r) hc).mp (h₂ x y)
  have hbound (x y : V) : ∃ M ≥ (0 : ℝ), ∀ t ≥ 1, ‖w y x t‖ ≤ M :=
    exists_norm_le_of_memLp_two_of_hasDerivAt (h₂w x y) (h₂w (A x) y) (hcont (A x) y) (hD x y)
  let q₀ := (N).mkQ
  let T₀ : Module.End ℂ (V ⧸ N) := (m : ℂ) • 1 - positiveCoinvariantSplit (πW)
  have hAT (z : V) : q₀ (A z) = T₀ (q₀ z) := by
    simp only [q₀, harrisBallNormalizedSplitAction, T₀, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, positiveCoinvariantSplit_mkQ]
  have hT (z : V ⧸ N) (hz : z ∈ S) : T₀ z ∈ S :=
    S.sub_mem (S.smul_mem _ hz) (hS hz)
  let W := S.comap q₀
  let A' : Module.End ℂ W := (A).restrict fun z hz => by
    change q₀ z ∈ S at hz
    change q₀ (A z) ∈ S
    rw [hAT]
    exact hT _ hz
  let q' : W →ₗ[ℂ] S := q₀.restrict fun _ hz => hz
  let T' : Module.End ℂ S := T₀.restrict hT
  have hq : Function.Surjective q' := by
    intro s
    obtain ⟨z, hz⟩ := (N).mkQ_surjective s.val
    have hzw : z ∈ W := by
      change (N).mkQ z ∈ S
      rw [hz]
      exact s.property
    exact ⟨⟨z, hzw⟩, Subtype.ext hz⟩
  let w' := (w y).comp W.subtype
  apply hasHalfLineExponentialDecay_of_finiteDimensional_quotient w' A' q' T' hq
    (fun z => Subtype.ext (hAT z.val)) (fun z => h₂w z.val y) _ (fun z => hD z.val y)
    ⟨x, hx⟩
  intro z hz
  exact normalizedCoefficient_decay_on_coinvariant_kernel U j π hU hd hbound y
    ((Submodule.Quotient.mk_eq_zero N).mp (congrArg Subtype.val hz))

include hU hd in
/-- Square-integrable radial coefficients with finite positive Lie coinvariants
decay exponentially after multiplication by the normalizing radial weight. -/
theorem hasHalfLineExponentialDecay_harrisBallNormalizedCoefficientMap [FiniteDimensional ℂ (V ⧸ N)]
    (h₂ : ∀ x y, MemLp (fun t => coeff t x y) 2 (harrisBallRadialMeasure m))
    (x y : V) : HasHalfLineExponentialDecay (w y x) :=
  hasHalfLineExponentialDecay_harrisBallNormalizedCoefficientMap_of_splitSubmodule U j π hU hd
    ⊤ (fun _ _ => Submodule.mem_top) h₂ x y Submodule.mem_top

end Langlands.Shimura
