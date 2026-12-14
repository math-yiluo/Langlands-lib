import Langlands.Analysis.PacketEigenvalues
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # Satake parameters of a discrete term in scalar packet moments -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Polynomial Langlands.Analysis
open scoped InnerProductSpace

namespace Langlands.Unramified

/-- A common majorant for the coefficients of the Euler polynomial. -/
def eulerCoefficientBound {n : ℕ} (s : Eigenvalues n) : ℝ :=
  ((s : Multiset ℂˣ).map fun z : ℂˣ => 1 + ‖(z : ℂ)‖).prod

private theorem coeff_bound (s : Multiset ℂˣ) (j : ℕ) :
    ‖((s.map fun z : ℂˣ => 1 - C (z : ℂ) * X).prod).coeff j‖ ≤
      (s.map fun z : ℂˣ => 1 + ‖(z : ℂ)‖).prod := by
  induction s using Multiset.induction_on generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (ih j) ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    cases j with
    | zero => rw [coeff_X_mul_zero, norm_zero]; exact (norm_nonneg _).trans (ih 0)
    | succ i => rw [coeff_X_mul]; exact ih i

variable {p r : ℕ} [Fact p.Prime] (K : PadicField p)

theorem norm_elementaryCoefficient_le {n : ℕ} (s : Eigenvalues n) (j : ℕ) :
    ‖elementaryCoefficient s j‖ ≤ eulerCoefficientBound s := by
  rw [elementaryCoefficient, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact coeff_bound _ _

/-- A bound for the Euler coefficients yields a bound on the joint squared
Hecke differences, uniform over the indicated Satake parameters. -/
theorem exists_standardHeckeScalar_sq_bound (A : Eigenvalues (r + 1)) (M : ℝ) :
    ∃ R : ℝ, ∀ s : Eigenvalues (r + 1), eulerCoefficientBound s ≤ M →
      ∑ i, ‖standardHeckeScalar K s i - standardHeckeScalar K A i‖ ^ 2 ≤ R := by
  let w (i : Fin (r + 2)) := (Real.sqrt (K.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
    (i.val * (r + 1 - i.val))
  refine ⟨∑ i, (‖w i‖ * M + ‖standardHeckeScalar K A i‖) ^ 2, fun s hs => ?_⟩
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [standardHeckeScalar, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_elementaryCoefficient_le s _).trans hs) (norm_nonneg _)

/-- Detection at a single spherical place. The continuous family is only
required to avoid the prescribed Satake parameter almost everywhere. -/
theorem satake_eq_of_packet_moments
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ν : Measure Z} {v : List (Fin (r + 2)) → E} {g : Z → ℂ} {c : ℂ}
    {A D : Eigenvalues (r + 1)} {b : Z → Eigenvalues (r + 1)}
    {T S : Fin (r + 2) → Module.End ℂ E}
    (h : HasScalarPacketMoments ν v g c
      (fun z => packetEigenvalueFactor (standardHeckeScalar K A) (standardHeckeScalar K (b z)))
      (packetEigenvalueFactor (standardHeckeScalar K A) (standardHeckeScalar K D)))
    (hv : ∀ i l, v (i :: l) = T i (v l) - standardHeckeScalar K A i • v l)
    (hadj : ∀ i x y, ⟪x, S i y⟫_ℂ = ⟪T i x, y⟫_ℂ)
    (hTT : ∀ i j, Commute (T i) (T j)) (hTS : ∀ i j, Commute (T i) (S j))
    {M : ℝ} (hM : ∀ᵐ z ∂ν, eulerCoefficientBound (b z) ≤ M)
    (hb : ∀ᵐ z ∂ν, b z ≠ A) {x : E} (hx : ∀ i, T i x = standardHeckeScalar K A i • x)
    (hne : ⟪x, v []⟫_ℂ ≠ 0) : c ≠ 0 ∧ D = A := by
  obtain ⟨R, hR⟩ := exists_standardHeckeScalar_sq_bound K A M
  have hscalar : ∀ᵐ z ∂ν, standardHeckeScalar K (b z) ≠ standardHeckeScalar K A := by
    filter_upwards [hb] with z hz he
    exact hz (eq_of_standardHeckeScalar_eq K (congrFun he))
  obtain ⟨hc, he⟩ := h.atom_of_eigenvector hv hadj hTT hTS
    (hM.mono fun z hz => hR (b z) hz) hscalar hx hne
  exact ⟨hc, eq_of_standardHeckeScalar_eq K (congrFun he)⟩

end Langlands.Unramified
