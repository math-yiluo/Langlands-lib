import Langlands.Covering.KazhdanPatterson.KPSphericalWordTests
import Langlands.LocalField.LocalFieldArithmetic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory MeasureTheory.Measure Langlands.Automorphic Langlands.BaseChange
open Langlands.Correspondence Langlands.Unramified Langlands.TraceFormula _root_.Polynomial
open scoped ComplexConjugate

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local instance (r : ℕ) : IsInvInvariant (sphericalHaar F r) := sphericalHaar_isInvInvariant F r
local instance (r : ℕ) : IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

abbrev Pair := Fin 2 → ℂˣ

def trace (z : Pair) : ℂ := (z 0 : ℂ) + z 1

def det (z : Pair) : ℂ := (z 0 : ℂ) * z 1

theorem det_ne_zero (z : Pair) : det z ≠ 0 := mul_ne_zero (z 0).ne_zero (z 1).ne_zero

def eval (z : Pair) := kpSatakeEvaluation F (Eigenvalues.ofTuple z)

def U : SphericalHeckeAlgebra F 1 :=
  ((Real.sqrt F.canonicalTopologicalData.residueCardinality : ℂ)⁻¹) • standardHeckeElement F 1 1

def D : SphericalHeckeAlgebra F 1 := standardHeckeElement F 1 2

private theorem first (z : Pair) : eval F z (standardHeckeElement F 1 1) =
    (Real.sqrt F.canonicalTopologicalData.residueCardinality : ℂ) * trace z := by
  rw [eval, kpSatakeEvaluation_spec]
  simp [standardHeckeScalar, elementaryCoefficient, Eigenvalues.eulerPolynomial_ofTuple,
    Fin.prod_univ_two, mul_coeff_one, coeff_sub, coeff_one, trace]

theorem eval_U (z : Pair) : eval F z (U F) = trace z := by
  have hq : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast Nat.zero_lt_of_lt F.canonicalTopologicalData.residueCardinality_gt_one
  rw [U, map_smul, smul_eq_mul, first, inv_mul_cancel_left₀ (by exact_mod_cast (Real.sqrt_pos.mpr hq).ne')]

theorem eval_D (z : Pair) : eval F z (D F) = det z := by
  change kpSatakeEvaluation F _ (standardHeckeElement F 1 (Fin.last 2)) = _
  rw [kpSatakeEvaluation_spec, standardHeckeScalar_last, elementaryCoefficient_ofTuple]
  have he (S : {S : Finset (Fin 2) // S.card = 2}) : S.1 = Finset.univ :=
    Finset.eq_univ_of_card S.1 (by simpa using S.property)
  have : Subsingleton {S : Finset (Fin 2) // S.card = 2} :=
    ⟨fun S S' => Subtype.ext ((he S).trans (he S').symm)⟩
  rw [Fintype.sum_subsingleton _ ⟨Finset.univ, by simp⟩]
  exact Fin.prod_univ_two _

/-- The two elementary conditions for an adjoint-preserving character. -/
def Hermitian (z : Pair) : Prop := ‖det z‖ = 1 ∧ det z * conj (trace z) = trace z

theorem eval_star {z : Pair} (hz : Hermitian z) (f : SphericalHeckeAlgebra F 1) :
    eval F z (star f) = conj (eval F z f) := by
  let s := Eigenvalues.ofTuple z
  have he : s = (conjSpectrum s).map Inv.inv := by
    apply PairedHecke.eq_map_inv_of_standardHeckeScalar F
    intro j
    rw [standardHeckeScalar_conjSpectrum]
    have h₁ : standardHeckeScalar F s 1 = _ :=
      (kpSatakeEvaluation_spec F s 1).symm.trans (first F z)
    have h₂ : standardHeckeScalar F s (Fin.last 2) = det z :=
      (kpSatakeEvaluation_spec F s 2).symm.trans (eval_D F z)
    rw [h₂]
    fin_cases j
    · change standardHeckeScalar F s 0 = det z * conj (standardHeckeScalar F s (Fin.last 2))
      rw [standardHeckeScalar_zero, h₂, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz.1]
      norm_num
    · change standardHeckeScalar F s 1 = det z * conj (standardHeckeScalar F s 1)
      rw [h₁, map_mul, Complex.conj_ofReal, mul_left_comm, hz.2]
    · change standardHeckeScalar F s (Fin.last 2) = det z * conj (standardHeckeScalar F s 0)
      rw [h₂, standardHeckeScalar_zero, map_one, mul_one]
  apply (isSatakeCharacter_adjoint_iff (kpSatakeEvaluation_spec F s)).mpr _ f
  exact (show conjSpectrum (s.map Inv.inv) = (conjSpectrum s).map Inv.inv by
    simp only [conjSpectrum, Sym.map_map, Function.comp_def, map_inv]).trans he.symm

variable {W : Type}

/-- A product of powers of the trace and integral powers of the determinant. -/
def word (l : List (W × ℕ × ℤ)) (z : W → Pair) : ℂ :=
  (l.map fun a => trace (z a.1) ^ a.2.1 * det (z a.1) ^ a.2.2).prod

variable (P : ((W → Pair) → ℂ) → Prop)
  (hadd : ∀ a b, P a → P b → P (fun z => a z + b z))
  (hscale : ∀ (c : ℂ) a, P a → P (fun z => c * a z))

include hadd hscale in
private theorem local_test (w : W) (f : SphericalHeckeAlgebra F 1) (g : (W → Pair) → ℂ)
    (h : ∀ (m : ℕ) (k : ℤ), P (fun z => trace (z w) ^ m * det (z w) ^ k * g z)) :
    P (fun z => eval F (z w) f * g z) := by
  have aux (a : SphericalHeckeAlgebra F 1)
      (ha : a ∈ Algebra.adjoin ℂ (Set.range (standardHeckeElement F 1))) :
      ∀ b : (W → Pair) → ℂ,
      (∀ (m : ℕ) (k : ℤ), P (fun z => trace (z w) ^ m * det (z w) ^ k * b z)) →
        P (fun z => eval F (z w) a * b z) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      intro b hb
      fin_cases j
      · simpa [eval] using hb 0 0
      · simp only [show (⟨1,by decide⟩ : Fin 3) = 1 from rfl, first, mul_assoc]
        simpa using hscale (Real.sqrt F.canonicalTopologicalData.residueCardinality)
          _ (hb 1 0)
      · change P (fun z => eval F (z w) (D F) * b z)
        simpa [eval_D] using hb 0 1
    | algebraMap c =>
      intro b hb
      simp only [AlgHom.commutes, Algebra.algebraMap_self_apply]
      exact hscale c _ (by simpa using hb 0 0)
    | add a b _ _ ia ib =>
      intro u hu
      simp only [map_add, add_mul]
      exact hadd _ _ (ia _ hu) (ib _ hu)
    | mul a b _ _ ia ib =>
      intro u hu
      simp only [map_mul, mul_assoc]
      apply ia
      intro m k
      simp only [mul_left_comm (_ * _) (eval F _ b)]
      apply ib
      intro n j
      convert hu (n + m) (j + k) using 1
      funext z
      rw [pow_add, zpow_add₀ (det_ne_zero _)]
      ring
  obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F 1 f
  have H := aux _ hm (fun z => det (z w) ^ (-(m : ℤ)) * g z) (by
    intro n k
    convert h n (k + -(m : ℤ)) using 1
    funext z
    rw [zpow_add₀ (det_ne_zero _)]
    ring)
  convert H using 1
  funext z
  rw [map_mul, map_pow, show eval F (z w) (standardHeckeElement F 1 (Fin.last 2)) = _ from eval_D F _,
    zpow_neg, zpow_natCast]
  field_simp [det_ne_zero]


include hadd hscale in
/-- Any linear identity on mixed moments holds on arbitrary spherical tensors. -/
theorem spherical_tests {q : W → ℕ} [∀ w, Fact (q w).Prime] (E : ∀ w, PadicField.{0} (q w))
    (hword : ∀ l : List (W × ℕ × ℤ), P (word l)) (T : Finset W)
    (f : ∀ w, SphericalHeckeAlgebra (E w) 1) :
    P (fun z => ∏ w ∈ T, eval (E w) (z w) (f w)) := by
  classical
  suffices ∀ l : List (W × ℕ × ℤ), P (fun z => word l z * ∏ w ∈ T, eval (E w) (z w) (f w)) by
    simpa [word] using this []
  induction T using Finset.induction_on with
  | empty => intro l; simpa using hword l
  | @insert w T hw ih =>
    intro l
    simp only [Finset.prod_insert hw, mul_left_comm (word _ _)]
    apply local_test (E w) P hadd hscale w
    intro m k
    simpa only [word, List.map_cons, List.prod_cons, mul_assoc] using ih ((w,m,k) :: l)


include hadd hscale in
/-- The extra place may already occur in the tensor. -/
theorem spherical_tests_mul {q : W → ℕ} [∀ w, Fact (q w).Prime] (E : ∀ w, PadicField.{0} (q w))
    (hword : ∀ l : List (W × ℕ × ℤ), P (word l)) (T : Finset W)
    (f : ∀ w, SphericalHeckeAlgebra (E w) 1) (w₀ : W) (g : SphericalHeckeAlgebra (E w₀) 1) :
    P (fun z => eval (E w₀) (z w₀) g * ∏ w ∈ T, eval (E w) (z w) (f w)) := by
  apply local_test (E w₀) P hadd hscale w₀
  intro m k
  let u := fun z : W → Pair => trace (z w₀) ^ m * det (z w₀) ^ k
  apply spherical_tests (fun a => P (fun z => u z * a z)) _ _ E _ T f
  · intro a b ha hb
    simp only [mul_add]
    exact hadd _ _ ha hb
  · intro c a ha
    simp only [mul_left_comm (u _)]
    exact hscale _ _ ha
  · intro l
    exact hword ((w₀,m,k) :: l)

end Langlands.KazhdanPatterson.RankTwoMoments
