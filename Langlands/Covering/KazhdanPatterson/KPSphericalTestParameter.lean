import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Representation.Unitary.CharacterPositivity
import Langlands.Representation.Hecke.UnitaryCornerCharacter
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof

/-! # Parameters and bounds for unitary spherical tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Correspondence Langlands.Unramified _root_.Polynomial

section Euler

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}

/-- The normalized first and nonvanishing last scalar are the two constraints
on the standard coordinates of an unordered tuple of nonzero complex numbers. -/
theorem existsUnique_kpStandardScalars (c : Fin (r + 2) → ℂ) (hc : c 0 = 1)
    (hl : c (Fin.last (r + 1)) ≠ 0) :
    ∃! s : Eigenvalues (r + 1), ∀ i, standardHeckeScalar F s i = c i := by
  let Q : ℂ := (Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℂ)
  have hQ : Q ≠ 0 := by
    have hp : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
      exact_mod_cast Nat.zero_lt_of_lt F.canonicalTopologicalData.residueCardinality_gt_one
    unfold Q
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  let a (i : Fin (r + 2)) : ℂ := Q ^ (i.val * (r + 1 - i.val)) * (-1) ^ i.val
  have ha (i : Fin (r + 2)) : a i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  let P : ℂ[X] := ∑ i : Fin (r + 2), monomial i.val (c i / a i)
  have hcoeff (i : Fin (r + 2)) : P.coeff i.val = c i / a i := by
    simp [P, coeff_monomial, Fin.val_inj]
  have hP0 : P.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, show 0 = (0 : Fin (r + 2)).val from rfl, hcoeff]
    simp [a, hc]
  have hdegree : P.natDegree = r + 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [P, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_monomial, ite_eq_right (by omega)]
    · change P.coeff (Fin.last (r + 1)).val ≠ 0
      rw [hcoeff]
      exact div_ne_zero hl (ha _)
  obtain ⟨s, hs⟩ := Eigenvalues.exists_eulerPolynomial P hP0
  let t : Eigenvalues (r + 1) := ⟨(s : Multiset ℂˣ), s.prop.trans hdegree⟩
  have ht : Eigenvalues.eulerPolynomial t = P := hs
  have h (i) : standardHeckeScalar F t i = c i := by
    rw [standardHeckeScalar, elementaryCoefficient, ← mul_assoc, ht, hcoeff]
    exact mul_div_cancel₀ _ (ha _)
  exact ⟨t, h, fun y hy => eq_of_standardHeckeScalar_eq F (fun i => (hy i).trans (h i).symm)⟩

end Euler

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ha : IsAdmissible ρ)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)

local notation "C" => Hecke.HeckeAlgebra.Corner μ K hK
local notation "χ" => kpSphericalCornerCharacter μ ρ ha K hK hd

/-- A unitary realization on the cover controls the character even without
any unitarity assertion about its transferred parameter. -/
theorem kpSphericalCornerCharacter_bound_star [IsInvInvariant μ] (hu : IsUnitarizable ρ) (f : C) :
    ‖χ f‖ ≤ (∫ g, ‖f g‖ ∂μ) ∧ χ (star f) = starRingEnd ℂ (χ f) := by
  obtain ⟨b⟩ := hu
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.mp hd
  have hn : b.inner v.val v.val ≠ 0 := fun h => hv (Subtype.ext (b.definite _ h))
  have hs (g : C) : Hecke.integratedAction μ ρ ha.1 (Character.cornerTestFunction μ K hK g) v =
      χ g • v.val := congrArg Subtype.val (cornerAction_eq_distribution_smul μ ρ ha K hK hd g v)
  constructor
  · have hi := Hecke.integratedAction_dual μ ρ ha.1 (Character.cornerTestFunction μ K hK f)
      v.val (b.rightFunctional v.val)
    rw [hs, map_smul, smul_eq_mul, b.rightFunctional_apply] at hi
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
    rw [← norm_mul, hi, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((Hecke.corner_integrable μ K hK f).norm.mul_const _)
      (Filter.Eventually.of_forall ?_)
    intro g
    rw [norm_mul, b.rightFunctional_apply]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : ‖b.inner v.val (ρ g v)‖ * ‖b.inner (ρ g v) v.val‖ ≤
        (b.inner v.val v.val).re * (b.inner (ρ g v) (ρ g v)).re :=
      InnerProductSpace.Core.inner_mul_inner_self_le (c := b.toInnerProductCore.toCore) _ _
    rw [← b.conj_inner_symm (ρ g v) v.val, Complex.norm_conj, b.invariant, ← sq, ← sq] at he
    exact (le_abs_self _).trans ((sq_le_sq.mp he).trans (Complex.abs_re_le_norm _))
  · have h := b.integratedAction_adjoint μ ha.1 (Character.cornerTestFunction μ K hK f) v.val v.val
    change b.inner (Hecke.integratedAction μ ρ ha.1 (Character.cornerTestFunction μ K hK (star f))
      v.val) v.val = _ at h
    rw [hs, hs, b.smul_left, ← b.rightFunctional_apply v.val (χ f • v.val),
      map_smul, smul_eq_mul, b.rightFunctional_apply] at h
    exact (starRingEnd ℂ).injective (by rw [starRingEnd_self_apply]; exact mul_right_cancel₀ hn h)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}
  (f : Fin (r + 2) → Hecke.HeckeAlgebra.Corner μ K hK)
  (h0 : kpSphericalCornerCharacter μ ρ ha K hK hd (f 0) = 1)
  (hl : kpSphericalCornerCharacter μ ρ ha K hK hd (f (Fin.last (r + 1))) ≠ 0)

/-- The parameter recovered from an array of corner tests with normalized
zeroth value and nonzero final value. -/
def kpSphericalTestParameter : Eigenvalues (r + 1) :=
  (existsUnique_kpStandardScalars F (fun i => χ (f i)) h0 hl).exists.choose

local notation "s" => kpSphericalTestParameter μ ρ ha K hK hd F f h0 hl

theorem kpSphericalTestParameter_spec (i : Fin (r + 2)) :
    standardHeckeScalar F s i = χ (f i) :=
  (existsUnique_kpStandardScalars F (fun i => χ (f i)) h0 hl).exists.choose_spec i

/-- The standard scalar and its complex conjugate can both be inserted as
actual operators on the fixed line, with a bound independent of the model. -/
theorem kpSphericalTestParameter_letters [IsInvInvariant μ] (hu : IsUnitarizable ρ)
    (i : Fin (r + 2)) :
    ‖standardHeckeScalar F s i‖ ≤ (∫ g, ‖f i g‖ ∂μ) ∧
    ∀ (b : Bool) (x : fixedVectors ρ K.toSubgroup),
      Hecke.cornerAction μ ρ ha.1 K hK (if b then star (f i) else f i) x =
        (if b then starRingEnd ℂ (standardHeckeScalar F s i) else standardHeckeScalar F s i) • x := by
  rw [kpSphericalTestParameter_spec]
  obtain ⟨hb, hs⟩ := kpSphericalCornerCharacter_bound_star μ ρ ha K hK hd hu (f i)
  refine ⟨hb, fun b x => ?_⟩
  rw [← hs]
  cases b <;> exact cornerAction_eq_distribution_smul μ ρ ha K hK hd _ x

end Langlands.KazhdanPatterson
