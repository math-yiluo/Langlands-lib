import Langlands.Global.Factors.RelativePolePairingStatement
import Langlands.Global.Factors.MeromorphicPoleComparisonProof
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Orders at `s = 0` of rational functions of `q^(-s)`

For a rational function `R` of `X` and an integer `q > 1`, the function
`s ↦ R(q^(-s))` is meromorphic at every point, and its order at `s = 0` is the
order of `R` at `X = 1`. For `R = 1 / P` with `P ≠ 0` this order is minus the
multiplicity of `1` as a root of `P`. Equal finite orders of two meromorphic
germs are realized by a holomorphic nonzero boundary factor.
-/

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Langlands.Global.PoleComparison

/-- A nonzero polynomial has order at `a` equal to the multiplicity of `a` as a root. -/
theorem meromorphicOrderAt_polynomial_eval {p : ℂ[X]} (hp : p ≠ 0) (a : ℂ) :
    meromorphicOrderAt (fun x => p.eval x) a = ((p.rootMultiplicity a : ℕ) : ℤ) := by
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have han : ∀ r : ℂ[X], AnalyticAt ℂ (fun x => r.eval x) a := fun r =>
    (Polynomial.differentiable r).analyticAt a
  rw [meromorphicOrderAt_eq_int_iff (han p).meromorphicAt]
  refine ⟨fun x => q.eval x, han q, ?_, ?_⟩
  · intro h
    exact hq (Polynomial.dvd_iff_isRoot.mpr h)
  · filter_upwards with x
    conv_lhs => rw [hpq]
    simp [eval_mul, eval_pow, zpow_natCast]

/-- A nonzero polynomial has no zeros in a punctured neighborhood of any point. -/
theorem eventually_polynomial_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) (a : ℂ) :
    ∀ᶠ x in 𝓝[≠] a, p.eval x ≠ 0 := by
  have hm : MeromorphicAt (fun x => p.eval x) a :=
    ((Polynomial.differentiable p).analyticAt a).meromorphicAt
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ?_
  rw [meromorphicOrderAt_polynomial_eval hp]
  exact WithTop.coe_ne_top

/-- Evaluation of a rational function is meromorphic at every point. -/
theorem meromorphicAt_ratFunc_eval (R : RatFunc ℂ) (a : ℂ) :
    MeromorphicAt (fun x => RatFunc.eval (RingHom.id ℂ) x R) a := by
  have hn : AnalyticAt ℂ (fun x => R.num.eval x) a :=
    (Polynomial.differentiable R.num).analyticAt a
  have hd : AnalyticAt ℂ (fun x => R.denom.eval x) a :=
    (Polynomial.differentiable R.denom).analyticAt a
  exact hn.meromorphicAt.div hd.meromorphicAt

/-- Near any point, `1 / P` evaluates to the reciprocal of `P`. -/
theorem ratFunc_eval_inv_algebraMap_eventuallyEq {P : ℂ[X]} (hP : P ≠ 0) (a : ℂ) :
    (fun x => RatFunc.eval (RingHom.id ℂ) x (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹) =ᶠ[𝓝[≠] a]
      fun x => (P.eval x)⁻¹ := by
  set R := (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹ with hR
  filter_upwards [eventually_polynomial_eval_ne_zero (RatFunc.denom_ne_zero R) a] with x hx
  have hP' : algebraMap ℂ[X] (RatFunc ℂ) P ≠ 0 := RatFunc.algebraMap_ne_zero hP
  have h1 : R * algebraMap ℂ[X] (RatFunc ℂ) P = 1 := inv_mul_cancel₀ hP'
  have hmul := RatFunc.eval_mul (RingHom.id ℂ) x (x := R) (y := algebraMap ℂ[X] (RatFunc ℂ) P)
    (by rwa [eval₂_id]) (by simp [RatFunc.denom_algebraMap])
  rw [h1, RatFunc.eval_one, RatFunc.eval_algebraMap] at hmul
  simp only [Algebra.algebraMap_self, RingHom.id_apply, eval₂_id] at hmul
  exact (eq_inv_of_mul_eq_one_left hmul.symm)

/-- The order of `1 / P` at `a` is minus the multiplicity of the root `a` of `P`. -/
theorem meromorphicOrderAt_ratFunc_eval_inv {P : ℂ[X]} (hP : P ≠ 0) (a : ℂ) :
    meromorphicOrderAt
        (fun x => RatFunc.eval (RingHom.id ℂ) x (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹) a =
      ((-(P.rootMultiplicity a : ℤ) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_congr (ratFunc_eval_inv_algebraMap_eventuallyEq hP a)]
  show meromorphicOrderAt (fun x => P.eval x)⁻¹ a = _
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_polynomial_eval hP a]
  rfl

section Spectral

variable {q : ℕ}

theorem spectralPoint_zero : RankinSelberg.spectralPoint q 0 = 1 := by
  simp [RankinSelberg.spectralPoint]

theorem differentiable_spectralPoint (hq : 1 < q) :
    Differentiable ℂ (RankinSelberg.spectralPoint q) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold RankinSelberg.spectralPoint
  exact Differentiable.const_cpow differentiable_id.neg (Or.inl hq0)

theorem deriv_spectralPoint_zero_ne_zero (hq : 1 < q) :
    deriv (RankinSelberg.spectralPoint q) 0 ≠ 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hd : HasDerivAt (fun s : ℂ => (q : ℂ) ^ (-s))
      ((q : ℂ) ^ (-(0 : ℂ)) * Complex.log q * (-1)) 0 :=
    (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hq0)
  have hlog : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.natCast_log]
    have : (1 : ℝ) < q := by exact_mod_cast hq
    exact_mod_cast (Real.log_pos this).ne'
  change deriv (fun s : ℂ => (q : ℂ) ^ (-s)) 0 ≠ 0
  rw [hd.deriv]
  simp [hlog]

/-- `s ↦ R(q^(-s))` is meromorphic at every point. -/
theorem meromorphicAt_spectral (hq : 1 < q) (R : RatFunc ℂ) (s : ℂ) :
    MeromorphicAt
      (fun s => RatFunc.eval (RingHom.id ℂ) (RankinSelberg.spectralPoint q s) R) s :=
  (meromorphicAt_ratFunc_eval R (RankinSelberg.spectralPoint q s)).comp_analyticAt
    ((differentiable_spectralPoint hq).analyticAt s)

/-- The order at `s = 0` of `R(q^(-s))` is the order of `R` at `X = 1`. -/
theorem meromorphicOrderAt_spectral_zero (hq : 1 < q) (R : RatFunc ℂ) :
    meromorphicOrderAt
        (fun s => RatFunc.eval (RingHom.id ℂ) (RankinSelberg.spectralPoint q s) R) 0 =
      meromorphicOrderAt (fun x => RatFunc.eval (RingHom.id ℂ) x R) 1 := by
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := fun x => RatFunc.eval (RingHom.id ℂ) x R)
    ((differentiable_spectralPoint hq).analyticAt 0) (deriv_spectralPoint_zero_ne_zero hq)
  rw [spectralPoint_zero] at h
  exact h

/-- The order at `s = 0` of `1 / P(q^(-s))` is minus the multiplicity of the root
`1` of `P`. -/
theorem meromorphicOrderAt_spectral_inv_zero (hq : 1 < q) {P : ℂ[X]} (hP : P ≠ 0) :
    meromorphicOrderAt
        (fun s => RatFunc.eval (RingHom.id ℂ) (RankinSelberg.spectralPoint q s)
          (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹) 0 =
      ((-(P.rootMultiplicity 1 : ℤ) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_spectral_zero hq, meromorphicOrderAt_ratFunc_eval_inv hP]

end Spectral

/-- Two meromorphic germs with the same finite order differ by a holomorphic
nonzero factor on a punctured neighborhood. -/
theorem exists_holomorphicUnitAt_mul_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z)
    (hfg : meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hne : meromorphicOrderAt f z ≠ ⊤) :
    ∃ b : ℂ → ℂ, HolomorphicUnitAt b z ∧ (fun w => b w * f w) =ᶠ[𝓝[≠] z] g := by
  obtain ⟨F, hFa, hF0, hFe⟩ := (meromorphicOrderAt_ne_top_iff hf).1 hne
  obtain ⟨G, hGa, hG0, hGe⟩ := (meromorphicOrderAt_ne_top_iff hg).1 (hfg ▸ hne)
  refine ⟨fun w => G w / F w, ⟨hGa.div hFa hF0, div_ne_zero hG0 hF0⟩, ?_⟩
  have hFev : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hFa.continuousAt.eventually_ne hF0)
  filter_upwards [hFe, hGe, hFev] with w h1 h2 h3
  rw [h1, h2, hfg, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Equal finite orders give the regular completed comparison with no omitted
places, the constant right boundary `1` and a holomorphic nonzero left boundary. -/
theorem exists_regularPairComparisonsAt {J : Type*} {A B : Type*}
    (left right : J → J → ℂ → ℂ) (z : ℂ)
    (hl : ∀ j k, MeromorphicAt (left j k) z) (hr : ∀ j k, MeromorphicAt (right j k) z)
    (hord : ∀ j k, meromorphicOrderAt (left j k) z = meromorphicOrderAt (right j k) z)
    (hfin : ∀ j k, meromorphicOrderAt (left j k) z ≠ ⊤) :
    ∃ b : J → J → ℂ → ℂ, RegularPairComparisonsAt
      ({ left := left, right := right,
         leftPlaces := fun _ _ => ∅, rightPlaces := fun _ _ => ∅,
         leftOmitted := fun _ _ _ _ => 1, rightOmitted := fun _ _ _ _ => 1,
         leftBoundary := b, rightBoundary := fun _ _ _ => 1 } :
        PairFactorComparisonData J A B) z := by
  choose b hb hbe using fun j k =>
    exists_holomorphicUnitAt_mul_eventuallyEq (hl j k) (hr j k) (hord j k) (hfin j k)
  refine ⟨b, fun j k => ⟨hl j k, hr j k, ?_, ?_, hb j k, ⟨analyticAt_const, one_ne_zero⟩, ?_⟩⟩
  · intro a ha
    simp at ha
  · intro a ha
    simp at ha
  · filter_upwards [hbe j k] with w hw
    simp only [completedProduct, omittedProduct, Finset.prod_empty, one_mul]
    exact hw

end Langlands.Global.PoleComparison

namespace Langlands.Global.PoleComparison

/-! ### The order at `X = 1` of a rational function -/

/-- The order at `X = 1` of the evaluation of a rational function. -/
def orderAtOne (R : RatFunc ℂ) : WithTop ℤ :=
  meromorphicOrderAt (fun x => RatFunc.eval (RingHom.id ℂ) x R) 1

/-- The integer order at `X = 1`: root multiplicity of `1` in the numerator minus
that in the denominator. -/
def orderAtOneInt (R : RatFunc ℂ) : ℤ :=
  (R.num.rootMultiplicity 1 : ℤ) - (R.denom.rootMultiplicity 1 : ℤ)

/-- Near any point, evaluation of a product is the product of the evaluations. -/
theorem ratFunc_eval_mul_eventuallyEq (R S : RatFunc ℂ) (a : ℂ) :
    (fun x => RatFunc.eval (RingHom.id ℂ) x (R * S)) =ᶠ[𝓝[≠] a]
      fun x => RatFunc.eval (RingHom.id ℂ) x R * RatFunc.eval (RingHom.id ℂ) x S := by
  filter_upwards [eventually_polynomial_eval_ne_zero (RatFunc.denom_ne_zero R) a,
    eventually_polynomial_eval_ne_zero (RatFunc.denom_ne_zero S) a] with x hR hS
  exact RatFunc.eval_mul _ _ (by rwa [eval₂_id]) (by rwa [eval₂_id])

theorem orderAtOne_mul (R S : RatFunc ℂ) :
    orderAtOne (R * S) = orderAtOne R + orderAtOne S := by
  unfold orderAtOne
  rw [meromorphicOrderAt_congr (ratFunc_eval_mul_eventuallyEq R S 1)]
  exact meromorphicOrderAt_mul (meromorphicAt_ratFunc_eval R 1) (meromorphicAt_ratFunc_eval S 1)

theorem orderAtOne_eq (R : RatFunc ℂ) (hR : R ≠ 0) :
    orderAtOne R = (orderAtOneInt R : WithTop ℤ) := by
  have hn : AnalyticAt ℂ (fun x => R.num.eval x) 1 :=
    (Polynomial.differentiable R.num).analyticAt 1
  have hd : AnalyticAt ℂ (fun x => R.denom.eval x) 1 :=
    (Polynomial.differentiable R.denom).analyticAt 1
  unfold orderAtOne
  change meromorphicOrderAt ((fun x => R.num.eval x) / (fun x => R.denom.eval x)) 1 = _
  rw [meromorphicOrderAt_div hn.meromorphicAt hd.meromorphicAt,
    meromorphicOrderAt_polynomial_eval (RatFunc.num_ne_zero hR),
    meromorphicOrderAt_polynomial_eval (RatFunc.denom_ne_zero R), orderAtOneInt]
  rfl

theorem orderAtOneInt_mul {R S : RatFunc ℂ} (hR : R ≠ 0) (hS : S ≠ 0) :
    orderAtOneInt (R * S) = orderAtOneInt R + orderAtOneInt S := by
  have h := orderAtOne_mul R S
  rw [orderAtOne_eq _ (mul_ne_zero hR hS), orderAtOne_eq _ hR, orderAtOne_eq _ hS] at h
  exact_mod_cast h

theorem orderAtOneInt_one : orderAtOneInt 1 = 0 := by
  simp [orderAtOneInt]

theorem orderAtOneInt_inv_algebraMap {P : ℂ[X]} (hP : P ≠ 0) :
    orderAtOneInt (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹ = -(P.rootMultiplicity 1 : ℤ) := by
  have h := meromorphicOrderAt_ratFunc_eval_inv hP 1
  rw [← orderAtOne, orderAtOne_eq _ (inv_ne_zero (RatFunc.algebraMap_ne_zero hP))] at h
  exact_mod_cast h

/-- The order at `X = 1` as an additive homomorphism on the units of `ℂ(X)`. -/
def orderAtOneHom : Additive (RatFunc ℂ)ˣ →+ ℤ where
  toFun u := orderAtOneInt ((Additive.toMul u : (RatFunc ℂ)ˣ) : RatFunc ℂ)
  map_zero' := by simp [orderAtOneInt_one]
  map_add' u w := by
    simp only [toMul_add, Units.val_mul]
    exact orderAtOneInt_mul (Additive.toMul u).ne_zero (Additive.toMul w).ne_zero

theorem orderAtOneHom_apply (u : Additive (RatFunc ℂ)ˣ) :
    orderAtOneHom u = orderAtOneInt ((Additive.toMul u : (RatFunc ℂ)ˣ) : RatFunc ℂ) := rfl

/-- The order at `s = 0` of `R(q^(-s))` is the integer order of `R` at `X = 1`. -/
theorem meromorphicOrderAt_spectral_zero_eq {q : ℕ} (hq : 1 < q) {R : RatFunc ℂ} (hR : R ≠ 0) :
    meromorphicOrderAt
        (fun s => RatFunc.eval (RingHom.id ℂ) (RankinSelberg.spectralPoint q s) R) 0 =
      (orderAtOneInt R : WithTop ℤ) := by
  rw [meromorphicOrderAt_spectral_zero hq, ← orderAtOne, orderAtOne_eq R hR]

open scoped Classical in
/-- The coefficient pairing of two basis classes is the Kronecker delta. -/
theorem pairing_generator_generator {ι : Type*} (a c : ι) :
    VirtualRepresentation.pairing (VirtualRepresentation.generator a)
      (VirtualRepresentation.generator c) = if a = c then 1 else 0 := by
  classical
  simp [VirtualRepresentation.pairing, VirtualRepresentation.extend,
    VirtualRepresentation.generator, VirtualRepresentation.coefficient,
    Finsupp.single_apply, eq_comm]

end Langlands.Global.PoleComparison
