import Langlands.Analysis.PolynomialExponentialLimitLoose
import Langlands.Global.AdelicEisensteinPositiveParametersProof
import Langlands.Global.AdelicExponentPolynomials
import Langlands.Global.FiniteTranslationExponentPolynomials
import Mathlib.Algebra.Group.ForwardDiff

/-! # Polynomial orbits from difference equations

A power of a raw exponent difference acts on the polynomial of an orbit as an iterated
forward difference times a nonzero character value. Surjectivity of the split logarithm
therefore turns a family of translation equations into a degree bound. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Analysis.PolyExpLimit (homPol homPol_smul homPol_le_pol exists_homogeneous)

section ForwardDifference

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem fwdDiff_iter_eq_zero_of_mem_polynomialFunctions {d : ℕ} (h : V) {p : V → ℂ}
    (hp : p ∈ polynomialFunctions V d) : (fwdDiff h)^[d + 1] p = 0 := by
  induction d generalizing p with
  | zero =>
    rw [Nat.zero_add, Function.iterate_one]
    exact polynomialDifference_eq_zero_of_mem_degree_zero h hp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (polynomialDifference_mem h hp)

private theorem fwdDiff_iter_homPol_at_zero {N : ℕ} {f : V → ℂ}
    (hf : f ∈ homPol V N) (v : V) : (fwdDiff v)^[N] f 0 = (N.factorial : ℂ) * f v := by
  have hscale (k : ℕ) : f (k • v) = (k : ℂ) ^ N * f v := by
    simpa only [Nat.cast_smul_eq_nsmul, Complex.ofReal_natCast] using
      homPol_smul hf (k : ℝ) v
  have hfactorial := congrFun (fwdDiff_iter_eq_factorial (R := ℂ) (n := N)) 0
  rw [fwdDiff_iter_eq_sum_shift] at hfactorial ⊢
  simp only [zero_add, hscale, nsmul_eq_mul, mul_one, Pi.natCast_apply] at hfactorial ⊢
  rw [← hfactorial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => (smul_mul_assoc _ _ _).symm

private theorem mem_of_fwdDiff_iter_succ_eq_zero {M : ℕ} {Q : V → ℂ}
    (hQ : Q ∈ polynomialFunctions V (M + 1)) (h : ∀ v, (fwdDiff v)^[M + 1] Q 0 = 0) :
    Q ∈ polynomialFunctions V M := by
  obtain ⟨H, hH, hsum⟩ := exists_homogeneous hQ
  let Ql := ∑ r ∈ Finset.range (M + 1), H r
  have hQl : Ql ∈ polynomialFunctions V M :=
    Submodule.sum_mem _ fun r hr => polynomialFunctions_mono
      (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) (homPol_le_pol r (hH r))
  have hsplit : Q = H (M + 1) + Ql := by
    funext v
    rw [hsum v, Finset.sum_range_succ, Pi.add_apply]
    dsimp only [Ql]
    rw [Finset.sum_apply, add_comm]
  rw [hsplit] at h ⊢
  have hzero : H (M + 1) = 0 := by
    funext v
    have hv := h v
    rw [fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_eq_zero_of_mem_polynomialFunctions v hQl,
      Pi.zero_apply, add_zero, fwdDiff_iter_homPol_at_zero (hH (M + 1))] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)
  simpa only [hzero, zero_add] using hQl

/-- A polynomial function on a real vector space whose `(d + 1)`-st forward differences
vanish in every direction has degree at most `d`. -/
theorem mem_polynomialFunctions_of_fwdDiff_iter_eq_zero {N d : ℕ} {Q : V → ℂ}
    (hQ : Q ∈ polynomialFunctions V N) (h : ∀ v, (fwdDiff v)^[d + 1] Q = 0) :
    Q ∈ polynomialFunctions V d := by
  induction N with
  | zero => exact polynomialFunctions_mono (Nat.zero_le d) hQ
  | succ M ih =>
    rcases le_or_gt (M + 1) d with hle | hlt
    · exact polynomialFunctions_mono hle hQ
    · refine ih (mem_of_fwdDiff_iter_succ_eq_zero hQ fun v => ?_)
      have hMd : M + 1 = (M - d) + (d + 1) := by omega
      rw [hMd, Function.iterate_add_apply, h v,
        Function.iterate_fixed (show fwdDiff v (0 : V → ℂ) = 0 from fwdDiff_const v 0)]
      rfl

end ForwardDifference

namespace StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type*} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G) (J : StandardIndex F G 𝓕.i 𝓕.ν)

private theorem orbit_pow_exponentDifference {lam : ComplexCharacterParameter F (𝓕.P J)}
    (y : 𝓕.positiveSplitComponent J) {g : AdelicGroupPoints F G}
    {φ : AdelicGroupPoints F G → ℂ} {p : RealCharacterDual F (𝓕.P J) → ℂ}
    (hp : ∀ x : 𝓕.positiveSplitComponent J, 𝓕.unnormalizedAction J x.val φ g =
      parameterPower F (𝓕.P J) lam x.val * p (characterLog F (𝓕.P J) x.val))
    (j : ℕ) (x : 𝓕.positiveSplitComponent J) :
    𝓕.unnormalizedAction J x.val ((𝓕.unnormalizedExponentDifference J lam y.val ^ j) φ) g =
      parameterPower F (𝓕.P J) lam x.val * parameterPower F (𝓕.P J) lam y.val ^ j *
        (fwdDiff (characterLog F (𝓕.P J) y.val))^[j] p (characterLog F (𝓕.P J) x.val) := by
  induction j generalizing x with
  | zero => simpa only [pow_zero, Module.End.one_apply, mul_one, Function.iterate_zero_apply] using hp x
  | succ j ih =>
    have hstep (ψ : AdelicGroupPoints F G → ℂ) :
        𝓕.unnormalizedAction J x.val (𝓕.unnormalizedExponentDifference J lam y.val ψ) g =
          𝓕.unnormalizedAction J (x * y).val ψ g -
            parameterPower F (𝓕.P J) lam y.val * 𝓕.unnormalizedAction J x.val ψ g := by
      change 𝓕.unnormalizedExponentDifference J lam y.val ψ
        (map F (𝓕.P J) G (𝓕.p J) x.val * g) = _
      rw [unnormalizedExponentDifference_apply]
      change 𝓕.unnormalizedAction J x.val (𝓕.unnormalizedAction J y.val ψ) g - _ =
        𝓕.unnormalizedAction J (x.val * y.val) ψ g - _
      rw [𝓕.positiveSplitComponent_mul_comm J x.2 y.2, unnormalizedAction_mul]
      rfl
    rw [pow_succ', Module.End.mul_apply, hstep, ih (x * y), ih x, Function.iterate_succ_apply',
      fwdDiff, show (x * y).val = x.val * y.val from rfl, parameterPower_mul, characterLog_mul,
      pow_succ]
    ring

/-- An orbit of unnormalized exponent `λ` has degree at most `d` if the `(d + 1)`-st power
of the raw difference at `λ` annihilates the function for every split-component shift. -/
theorem hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero
    {lam : ComplexCharacterParameter F (𝓕.P J)} {φ : AdelicGroupPoints F G → ℂ}
    (hφ : 𝓕.HasUnnormalizedExponent J lam φ) {d : ℕ}
    (h : ∀ y : 𝓕.positiveSplitComponent J,
      (𝓕.unnormalizedExponentDifference J lam y.val ^ (d + 1)) φ = 0) :
    𝓕.HasPolynomialOrbit J lam d φ := by
  obtain ⟨N, hN⟩ := hφ
  intro g
  obtain ⟨Q, hQ, hQφ⟩ := hN g
  refine ⟨Q, mem_polynomialFunctions_of_fwdDiff_iter_eq_zero hQ fun v => ?_, hQφ⟩
  let r : ParabolicRootPresentation (𝓕.p J) (𝓕.l J) (𝓕.a J) :=
    ⟨⟨𝓕.T, 𝓕.i, 𝓕.ν, J.val, 𝓕.f J⟩, 𝓕.isCompatible J⟩
  have hsurj : Function.Surjective
      (fun x : 𝓕.positiveSplitComponent J => characterLog F (𝓕.P J) x.val) :=
    (eisensteinPositiveParameters F G (𝓕.P J) (𝓕.M J) (𝓕.A J) (𝓕.p J) (𝓕.l J) (𝓕.a J) r).1
  have hq (x : 𝓕.positiveSplitComponent J) : 𝓕.unnormalizedAction J x.val φ g =
      parameterPower F (𝓕.P J) lam x.val * Q (characterLog F (𝓕.P J) x.val) := by
    rw [← hQφ x.val x.2, mul_left_comm, ← parameterPower_add, add_neg_cancel]
    simp [parameterPower]
  obtain ⟨y, rfl⟩ := hsurj v
  funext u
  obtain ⟨x, rfl⟩ := hsurj u
  have hx := 𝓕.orbit_pow_exponentDifference J y hq (d + 1) x
  rw [h y, show 𝓕.unnormalizedAction J x.val 0 g = 0 from rfl] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left (mul_ne_zero (Complex.exp_ne_zero _)
    (pow_ne_zero _ (Complex.exp_ne_zero _)))

end StandardParabolicFamily

end Langlands.Global
