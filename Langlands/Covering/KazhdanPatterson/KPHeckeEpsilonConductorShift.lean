import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar
import Langlands.Global.Factors.HeckeTrivialEpsilonCovolume

/-! # The Tate epsilon shift and the selected-place Haar scale -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace InfinitePlace
open Langlands.Global Langlands.HarmonicAnalysis
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open FunctionalEquationComparison.RelativeWeilEngine
open scoped BigOperators Classical NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The product of residue cardinalities to the local multiplicative conductor
exponents on a finite set of places. -/
def kpSelectedConductorNorm (χ : HeckeCharacter K) (S : Finset (FinitePlace K)) : ℂ :=
  ∏ v ∈ S, ((topologicalData v).residueCardinality : ℂ) ^
    (topologicalData v).multiplicativeConductor (χ.finiteComponent v)

variable
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μ : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

private theorem finiteEpsilon_mul_trivial_sq_mul_conductor (χ : HeckeCharacter K)
    (v : FinitePlace K) (s : ℂ) :
    finiteEpsilon χ ψf μ v (s + 1) *
        ((finiteEpsilon 1 ψf μ v 0) ^ 2 *
          ((topologicalData v).residueCardinality : ℂ) ^
            (topologicalData v).multiplicativeConductor (χ.finiteComponent v)) =
      finiteEpsilon χ ψf μ v s := by
  let T := topologicalData v
  let q : ℝ := T.residueCardinality
  let k := T.additiveConductor (ψf v)
  let f := T.multiplicativeConductor (χ.finiteComponent v)
  let m := Hecke.latticeMass T (ψf v) (μ v) 0
  have hq : 0 < q := residueCardinality_pos' T
  have hq₀ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hm : finiteEpsilon 1 ψf μ v 0 * (m : ℂ) = 1 :=
    finiteEpsilon_trivial_zero_mul_latticeMass ψf μ v
  have hmass : Hecke.latticeMass T (ψf v) (μ v) k = q ^ k * m := by
    unfold m
    rw [Hecke.latticeMass_eq T (ψf v) (μ v) k, Hecke.latticeMass_eq T (ψf v) (μ v) 0]
    simp [q]
  have hqmass : q ^ k * m ^ 2 = 1 := by
    have h := Hecke.latticeMass_mul_dual T (ψf v) (μ v) 0
    rw [sub_zero, hmass] at h
    change m * (q ^ k * m) = 1 at h
    linear_combination h
  have hqmass' : (q : ℂ) ^ k * (m : ℂ) ^ 2 = 1 := by exact_mod_cast hqmass
  have he₀ : (finiteEpsilon 1 ψf μ v 0) ^ 2 = (q : ℂ) ^ k := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul (hm.trans_ne one_ne_zero)))
    rw [← mul_pow, hm, one_pow, hqmass']
  have hbase : Complex.exp (finiteEpsilonLogSlope χ ψf v) = (q : ℂ) ^ (-(k + (f : ℤ))) := by
    change Complex.exp (-((k + (f : ℤ) : ℤ) : ℂ) * (Real.log q : ℂ)) = _
    rw [← Int.cast_neg, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hq]
  have hscale : Complex.exp (finiteEpsilonLogSlope χ ψf v) *
      ((finiteEpsilon 1 ψf μ v 0) ^ 2 * (q : ℂ) ^ f) = 1 := by
    have hf : (q : ℂ) ^ f = (q : ℂ) ^ (f : ℤ) := by simp
    rw [hbase, he₀, hf, ← zpow_add₀ hq₀, ← zpow_add₀ hq₀, neg_add_cancel, zpow_zero]
  change finiteEpsilon χ ψf μ v (s + 1) *
      ((finiteEpsilon 1 ψf μ v 0) ^ 2 * (q : ℂ) ^ f) = _
  rw [finiteEpsilon_eq_zero_mul_exp χ ψf μ v (s + 1), mul_add, mul_one, Complex.exp_add,
    mul_assoc, mul_assoc, hscale, mul_one, ← finiteEpsilon_eq_zero_mul_exp]

private theorem epsilonPower_shift {b c a : ℂ} {e : ℕ} (hb : b ≠ 0) (hc : c ^ 2 = b ^ e) (s : ℂ) :
    c * a * b ^ ((e : ℂ) * (s + 1 - 1)) * (c * b ^ (-(e : ℂ))) ^ 2 =
      c * a * b ^ ((e : ℂ) * (s - 1)) := by
  rw [show (e : ℂ) * (s + 1 - 1) = (e : ℂ) * (s - 1) + e by ring,
    Complex.cpow_add _ _ hb, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_natCast, mul_pow, hc]
  field_simp [pow_ne_zero e hb]

private theorem realEpsilon_shift_mul_trivial_sq (d : RealCharacterData) (a : ℝˣ) (s : ℂ) :
    let c := NNReal.sqrt ‖(a : ℝ)‖₊
    let hc := NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)
    (d.epsilon a c hc (s + 1) : ℂ) * (trivialRealCharacterData.epsilon a c hc 0 : ℂ) ^ 2 =
      (d.epsilon a c hc s : ℂ) := by
  intro c hc
  let b : ℂ := (|(a : ℝ)| : ℝ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  have hsq : (c : ℂ) ^ 2 = b ^ 1 := by
    simp only [c, Real.coe_sqrt, coe_nnnorm, Real.norm_eq_abs, ← Complex.ofReal_pow,
      Real.sq_sqrt (abs_nonneg _), b, pow_one]
  have h := epsilonPower_shift (a := (d.character a : ℂ) * Complex.I ^ d.parity.val) hb hsq s
  simp only [RealCharacterData.coe_epsilon, trivialRealCharacterData, ContinuousMonoidHom.coe_one,
    Pi.one_apply, Units.val_one, mul_one, Fin.val_zero, pow_zero, zero_sub]
  simp only [b, Nat.cast_one, one_mul] at h
  convert h using 1 <;> ring

private theorem complexEpsilon_shift_mul_trivial_sq (d : ComplexCharacterData) (a : ℂˣ) (s : ℂ) :
    let c := ‖(a : ℂ)‖₊
    let hc := nnnorm_pos.mpr a.ne_zero
    (d.epsilon a c hc (s + 1) : ℂ) * (trivialComplexCharacterData.epsilon a c hc 0 : ℂ) ^ 2 =
      (d.epsilon a c hc s : ℂ) := by
  intro c hc
  let b : ℂ := (‖(a : ℂ)‖ : ℝ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
  have hsq : (c : ℂ) ^ 2 = b ^ 2 := rfl
  have h := epsilonPower_shift (a := (d.character a : ℂ) * Complex.I ^ d.weight.natAbs) hb hsq s
  simp only [ComplexCharacterData.coe_epsilon, trivialComplexCharacterData,
    ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one, mul_one, Int.natAbs_zero, pow_zero,
    zero_sub, mul_neg, mul_one]
  simp only [b, Nat.cast_ofNat] at h
  convert h using 1 <;> ring

/-- For the actual Tate factors, translating the spectral parameter by one
changes the partial epsilon product by the reciprocal of the squared
integer-lattice covolume times the selected conductor norm. -/
def KPHeckeEpsilonConductorShiftStatement (ψ : UnitaryAdditiveCharacter (Adeles K)) : Prop :=
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ (S : Finset (FinitePlace K)), (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0) →
  ∀ (χ : HeckeCharacter K) dR dC (s : ℂ),
    let E (z : ℂ) := (∏ v ∈ S, finiteEpsilon χ ψf μ v z) * heckeInfiniteEpsilon dR dC aR aC z
    E (s + 1) * ((kpSelectedPlaceCovolume K : ℂ) ^ 2 * kpSelectedConductorNorm χ S) = E s

set_option maxHeartbeats 650000 in
theorem kpHeckeEpsilonConductorShift (ψ : UnitaryAdditiveCharacter (Adeles K)) :
    KPHeckeEpsilonConductorShiftStatement ψf μ aR aC ψ := by
  intro hdiag hf hR hC S hS χ dR dC s
  have hcov : trivialHeckeEpsilon ψf μ aR aC S 0 = (kpSelectedPlaceCovolume K : ℂ) :=
    heckeTrivialEpsilonCovolume ψf μ aR aC ψ hdiag hf hR hC S hS
  have hF :
      (∏ v ∈ S, finiteEpsilon χ ψf μ v (s + 1)) *
          ((∏ v ∈ S, finiteEpsilon 1 ψf μ v 0) ^ 2 * kpSelectedConductorNorm χ S) =
        ∏ v ∈ S, finiteEpsilon χ ψf μ v s := by
    rw [kpSelectedConductorNorm, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => finiteEpsilon_mul_trivial_sq_mul_conductor ψf μ χ v s
  have hI : heckeInfiniteEpsilon dR dC aR aC (s + 1) *
      (heckeInfiniteEpsilon (fun _ => trivialRealCharacterData)
        (fun _ => trivialComplexCharacterData) aR aC 0) ^ 2 =
        heckeInfiniteEpsilon dR dC aR aC s := by
    simp only [heckeInfiniteEpsilon, mul_pow]
    rw [mul_mul_mul_comm]
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun v _ => realEpsilon_shift_mul_trivial_sq (dR v) (aR v) s)
      (Finset.prod_congr rfl fun v _ => complexEpsilon_shift_mul_trivial_sq (dC v) (aC v) s)
  dsimp only
  rw [← hcov, trivialHeckeEpsilon, mul_pow, ← hF, ← hI]
  ring

end Langlands.KazhdanPatterson
