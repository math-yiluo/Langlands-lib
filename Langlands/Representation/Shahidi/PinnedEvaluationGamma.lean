import Langlands.Automorphic.PrincipalSeriesAutomorphicGamma
import Langlands.Correspondence.UnramifiedPairFactors
import Langlands.Representation.RankinSelberg.HighlyRamified.ShellExpansion
import Langlands.Representation.Unramified.PrincipalSeriesDuality

/-! # The pair gamma factor for the trivial unramified tuples -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Correspondence GodementJacquet Polynomial RankinSelberg Unramified

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance (n : ℕ) : TopologicalSpace (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearTopology n
private local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearTopologicalGroup n

/-- The reflected quotient of the trivial Euler polynomial, with multiplicity
one for each cross-block pair of inducing characters. -/
def trivialUnramifiedPairGamma (m n : ℕ) : RatFunc ℂ :=
  rationalGammaExpression (LocalFactor.residueReflection F) 1 0 (1 - X) (1 - X) ^
    ((m + 1) * (n + 1))

private theorem tateRationalGamma_unramifiedOne (ψ : NontrivialAdditiveCharacter F)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hψ : F.canonicalTopologicalData.additiveConductor ψ = 0) :
    tateRationalGamma F ψ ν.val (character F 1) =
      rationalGammaExpression (LocalFactor.residueReflection F) 1 0 (1 - X) (1 - X) := by
  have hχ := multiplicativeConductor_character F (1 : ℂˣ)
  have he : Padic.tateEpsilonCoefficient F ν.val (character F 1) ψ = 1 := by
    apply Units.ext
    rw [Padic.coe_tateEpsilonCoefficient, Units.val_one]
    exact Global.HeckeFunctionalEquation.epsilon_eq_one_of_conductors_eq_zero
      F.canonicalTopologicalData (character F 1) ψ ν hχ hψ 0
  have hm : LocalFactor.PadicAbelian.epsilonExponent F.canonicalTopologicalData
      (character F 1) ψ = 0 := by
    simp [LocalFactor.PadicAbelian.epsilonExponent, hχ, hψ]
  rw [tateRationalGamma, he, hm, ← character_inv, inv_one, lPolynomial_character]
  simp

/-- For conductor-zero `ψ` and its self-dual Haar measure, the pair of trivial
unramified principal series, with the second smoothly dualized, has the
reflected Euler quotient as its JPSS gamma factor. -/
theorem isPadicSymmetricGammaFactor_trivialUnramifiedSmoothDual
    (ψ : NontrivialAdditiveCharacter F)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hψ : F.canonicalTopologicalData.additiveConductor ψ = 0) (m n : ℕ) :
    IsPadicSymmetricGammaFactor F ψ ν.val
      (principalSeriesOfTuple F (fun _ : Fin (m + 1) => 1))
      (smoothContragredient (principalSeriesOfTuple F (fun _ : Fin (n + 1) => 1)))
      (trivialUnramifiedPairGamma F m n) := by
  have htuple : (fun _ : Fin (n + 1) => (1 : ℂˣ)⁻¹) = (fun _ => 1) :=
    funext fun _ => inv_one
  let e : (smoothContragredient (principalSeriesOfTuple F (fun _ : Fin (n + 1) => 1))).Equiv
      (principalSeriesOfTuple F (fun _ : Fin (n + 1) => 1)) :=
    htuple ▸ principalSeriesOfTupleSmoothDualEquiv F (fun _ : Fin (n + 1) => 1)
  apply (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl _) e).mpr
  change IsPadicSymmetricGammaFactor F ψ ν.val
    (principalSeries F m (fun _ => character F 1)) (principalSeries F n (fun _ => character F 1))
    (trivialUnramifiedPairGamma F m n)
  have h := isPadicSymmetricGammaFactor_principalSeries F ψ ν.val ν.property
    (fun _ : Fin (m + 1) => character F 1) (fun _ : Fin (n + 1) => character F 1)
  simpa only [character_mul, mul_one, tateRationalGamma_unramifiedOne F ψ ν hψ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    trivialUnramifiedPairGamma] using h

/-- The reflected Euler quotient is regular and nonzero on `Re(s) > 1`.
Here the reflected argument is written as the spectral point of `1 - s`. -/
theorem trivialUnramifiedPairGamma_at_spectralPoint (m n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    let q := F.canonicalTopologicalData.residueCardinality
    let z := spectralPoint q s
    let z' := spectralPoint q (1 - s)
    (trivialUnramifiedPairGamma F m n).denom.eval z ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) z (trivialUnramifiedPairGamma F m n) =
        ((1 - z) / (1 - z')) ^ ((m + 1) * (n + 1)) ∧
      RatFunc.eval (RingHom.id ℂ) z (trivialUnramifiedPairGamma F m n) ≠ 0 := by
  let q := F.canonicalTopologicalData.residueCardinality
  let z := spectralPoint q s
  let z' := spectralPoint q (1 - s)
  have hq : 1 < q := F.canonicalTopologicalData.residueCardinality_gt_one
  have hqpos : 0 < q := Nat.zero_lt_one.trans hq
  have hqR : 1 < (q : ℝ) := by exact_mod_cast hq
  have hz : z ≠ 0 := spectralPoint_ne_zero hq s
  have hzn : ‖z‖ < 1 := by
    dsimp [z]
    rw [HighlyRamified.norm_spectralPoint hqpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hqR (by linarith)
  have hz'n : 1 < ‖z'‖ := by
    dsimp [z']
    rw [HighlyRamified.norm_spectralPoint hqpos, Complex.sub_re, Complex.one_re]
    exact Real.one_lt_rpow hqR (by linarith)
  have hd : 1 - z' ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hz'n; linarith
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hzn; linarith
  have href : (LocalFactor.residueReflection F : ℂ) / z = z' := by
    rw [LocalFactor.coe_residueReflection]
    exact (spectralPoint_one_sub hq s).symm
  have hPd : (1 - X : ℂ[X]).eval ((LocalFactor.residueReflection F : ℂ) / z) ≠ 0 := by
    rw [href]
    simpa using hd
  have hreg := regular_rationalGammaExpression (LocalFactor.residueReflection F) 1 0
    (1 - X) (1 - X) hz hPd
  have hev := eval_rationalGammaExpression (LocalFactor.residueReflection F) 1 0
    (1 - X) (1 - X) hz hPd
  have hvalue : RatFunc.eval (RingHom.id ℂ) z (trivialUnramifiedPairGamma F m n) =
      ((1 - z) / (1 - z')) ^ ((m + 1) * (n + 1)) := by
    rw [trivialUnramifiedPairGamma, RationalEvaluation.eval_pow hreg, hev, href]
    simp
  exact ⟨hreg.pow _, hvalue, hvalue ▸ pow_ne_zero _ (div_ne_zero hn hd)⟩

end Langlands.Shahidi
