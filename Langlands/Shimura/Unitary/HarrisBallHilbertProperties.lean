import Langlands.Representation.Archimedean.SquareIntegrableCoefficients
import Langlands.Shimura.Unitary.HarrisBallCoefficientEstimate
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Unitarity, square-integrability and admissibility on the ball -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "P" => ballPolynomialSpace W
local notation "π" => ballUnitaryPolynomialAction W τ hτ hW (d := d)

/-- The norm-one group acts by linear isometries on the polynomial closure. -/
def ballUnitaryPolynomialIsometry (g : G) : P →ₗᵢ[ℂ] P where
  toLinearMap := (π g).toLinearMap
  norm_map' := norm_ballUnitaryPolynomialAction W τ hτ hW g

theorem inner_ballUnitaryPolynomialAction (g : G) (x y : P) :
    ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (ballUnitaryPolynomialIsometry W τ hτ hW g).inner_map_map x y

variable [FiniteDimensional ℂ F] [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)

set_option maxHeartbeats 600000 in
include hirr in
/-- Intertwiners from a finite-dimensional compact representation take values
in the degrees whose phase scalars occur in the source. -/
theorem isAdmissible_ballUnitaryPolynomialAction : Langlands.Archimedean.IsAdmissible π K := by
  classical
  intro q σ _
  obtain ⟨k, u, η, hu, hk, hη, hpow, hη₀⟩ := exists_ballUnitaryCompactPhase (d := d) τ hirr
  let U := ballUnitaryPolynomialIsometry W τ hτ hW k.val
  let eigen : ℕ → ℂ := fun n => η * u ^ n
  let V : Module.End ℂ (Fin q → ℂ) := Matrix.toLin' (σ k)
  let D := ballPolynomialDegree W
  have hU (n : ℕ) (x : P) (hx : x ∈ D n) : U x = eigen n • x := by
    change x ∈ ballPolynomialDegree W n at hx
    rw [ballPolynomialDegree_eq_eigenspace W τ hτ hW ballUnitaryCompactMatrix
      ballUnitaryCompactMatrix_mem hu hk hη hpow hη₀] at hx
    exact Module.End.mem_eigenspace_iff.mp hx
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have heigen (n : ℕ) : eigen n ≠ 0 := mul_ne_zero hη₀ (pow_ne_zero n hu₀)
  have hdistinct : Function.Injective eigen := fun _ _ he => hpow (mul_left_cancel₀ hη₀ he)
  let s : Set ℕ := eigen ⁻¹' {c | V.HasEigenvalue c}
  have hs : s.Finite := V.finite_hasEigenvalue.preimage hdistinct.injOn
  let : Finite s := hs
  let T := intertwiners π K q σ
  let e := Pi.basisFun ℂ (Fin q)
  let : ∀ n : s, FiniteDimensional ℂ (D n.val) :=
    fun n => instFiniteDimensionalBallPolynomialDegree W n.val
  let Q := ∀ n : s, Fin q → D n.val
  let : AddCommGroup Q := inferInstanceAs (AddCommGroup (∀ n : s, Fin q → D n.val))
  let : Module ℂ Q := inferInstanceAs (Module ℂ (∀ n : s, Fin q → D n.val))
  let : FiniteDimensional ℂ Q :=
    inferInstanceAs (FiniteDimensional ℂ (∀ n : s, Fin q → D n.val))
  let B : T →ₗ[ℂ] Q :=
    { toFun := fun t n j => (D n.val).orthogonalProjectionOnto (t.val (e j))
      map_add' := fun t t' => by
        funext n j
        exact (D n.val).orthogonalProjectionOnto.map_add (t.val (e j)) (t'.val (e j))
      map_smul' := fun a t => by
        funext n j
        exact (D n.val).orthogonalProjectionOnto.map_smul a (t.val (e j)) }
  change FiniteDimensional ℂ T
  have hzero (t : T) (ht : B t = 0) : t = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change t.val v = 0
    apply eq_zero_of_forall_starProjection_eq_zero D (topologicalClosure_iSup_ballPolynomialDegree W)
    intro n
    by_cases hn : n ∈ s
    · let A : (Fin q → ℂ) →ₗ[ℂ] D n :=
        (D n).orthogonalProjectionOnto.toLinearMap.comp t.val
      have hA : A = 0 := by
        apply e.ext
        intro j
        exact congrFun (congrFun ht ⟨n, hn⟩) j
      exact congrArg Subtype.val (LinearMap.congr_fun hA v)
    · have he : V.eigenspace (eigen n) = ⊥ := by
        by_contra hn'
        exact hn hn'
      have hsurj : Function.Surjective (V - eigen n • (1 : Module.End ℂ (Fin q → ℂ))) :=
        LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp (by
          simpa only [Module.End.eigenspace_def] using he))
      obtain ⟨z, hz⟩ := hsurj v
      have hz' : V z - eigen n • z = v := hz
      have ht' : t.val (V z) = U (t.val z) := t.property k z
      rw [← hz', map_sub t.val, map_smul t.val, ht', map_sub (D n).starProjection,
        map_smul (D n).starProjection, starProjection_isometry_apply D U eigen hU heigen, sub_self]
  have hB : Function.Injective B := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub B, hxy, sub_self]
  exact FiniteDimensional.of_injective (V₂ := Q) B hB

variable [Fintype I] [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableInv (HarrisUnitaryGroup (r + 1) I d)]

include hirr in
/-- All coefficients of the weighted polynomial closure are square-integrable. -/
theorem memLp_ballUnitaryPolynomial_coeff (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (x y : P) : MemLp (fun g : G => ⟪x, π g y⟫_ℂ) 2 μ := by
  have hcont (x y : P) : Continuous (fun g : G => ⟪x, π g y⟫_ℂ) := by
    have hy := (continuous_ballUnitaryPolynomialAction (d := d) W τ hτ hW).comp
      (continuous_id.prodMk (continuous_const (y := y)))
    exact continuous_const.inner hy
  let : CompleteSpace P := IsComplete.completeSpace_coe
    ((Submodule.isClosed_topologicalClosure _).isComplete)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let c := ballPolynomialConstant W v
  have hc : c ≠ 0 := by
    intro he
    apply hv
    apply ballPolynomialConstant_injective W τ hW
    simpa [c] using he
  have hbounded (ν : Measure G) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
      [SFinite ν] [IsFiniteMeasureOnCompacts ν] : c ∈ boundedCoefficientVectors π ν :=
    ⟨ballConstantCoefficientBound W τ hW ν v, ballConstantCoefficientBound_lt_top W τ hW ν v,
      eLpNorm_ballPolynomialConstant_coeff W τ hτ hW hirr ν v⟩
  exact memLp_coefficient_of_bounded hcont (inner_ballUnitaryPolynomialAction W τ hτ hW)
    (isTopologicallyIrreducible_ballUnitaryPolynomialAction W τ hW hτ hirr) hc
    (hbounded μ) (hbounded μ.inv) x y

end Langlands.Shimura
