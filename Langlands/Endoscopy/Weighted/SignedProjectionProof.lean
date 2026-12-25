import Langlands.Endoscopy.Weighted.SignedProjection
import Langlands.Endoscopy.Weighted.ChamberWeightProof
import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.WeightProjectionProof

/-! # Polynomial continuation of the centralizer weight identity: proof -/

noncomputable section
open Classical Module Polynomial

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Heights whose negatives form a positive orthogonal set form an orthogonal set. -/
private lemma orthogonal_of_neg_pos {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a (-Y)) :
    IsOrthogonalHeights R a Y := by
  intro S hS S' hS' v hv
  obtain ⟨r, -, hr⟩ := hY S hS S' hS' v hv
  refine ⟨-r, ?_⟩
  rw [neg_smul, ← hr]
  simp only [Pi.neg_apply, neg_sub_neg, neg_sub]

/-- Differences of heights in the signed convention form an orthogonal set. -/
private lemma orthogonal_of_signed {H : Finset E → a} (hH : SignedHeight R a H) :
    IsOrthogonalHeights R a H := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hH
  intro S hS S' hS' v hv
  obtain ⟨r, -, hr⟩ := hU S hS S' hS' v hv
  obtain ⟨s, -, hs⟩ := hV S hS S' hS' v hv
  refine ⟨s - r, ?_⟩
  rw [sub_smul, ← hs, ← hr]
  simp only [Pi.sub_apply, Pi.neg_apply]
  abel

/-- Orthogonal sets are stable under the lines `H + tK`. -/
private lemma orthogonal_line {H K : Finset E → a} (hH : IsOrthogonalHeights R a H)
    (hK : IsOrthogonalHeights R a K) (t : ℝ) : IsOrthogonalHeights R a (H + t • K) := by
  intro S hS S' hS' v hv
  obtain ⟨r, hr⟩ := hH S hS S' hS' v hv
  obtain ⟨s, hs⟩ := hK S hS S' hS' v hv
  refine ⟨r + t * s, ?_⟩
  rw [add_smul, mul_smul, ← hr, ← hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

/-- Negatives of heights forming positive orthogonal sets stay so along `U + tV`, `t ≥ 0`. -/
private lemma pos_line {U V : Finset E → a} (hU : IsPositiveOrthogonalSet R a (-U))
    (hV : IsPositiveOrthogonalSet R a (-V)) {t : ℝ} (ht : 0 ≤ t) :
    IsPositiveOrthogonalSet R a (-(U + t • V)) := by
  intro S hS S' hS' v hv
  obtain ⟨r, hr0, hr⟩ := hU S hS S' hS' v hv
  obtain ⟨s, hs0, hs⟩ := hV S hS S' hS' v hv
  refine ⟨r + t * s, add_nonneg hr0 (mul_nonneg ht hs0), ?_⟩
  rw [add_smul, mul_smul, ← hr, ← hs]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_sub, smul_neg]
  abel

/-- The degree of the polynomial of the line formula. -/
private lemma natDegree_line {ι : Type*} (s : Finset ι) (c : ℂ) (x y z : ι → ℂ) (n : ℕ) :
    (C c * ∑ i ∈ s, (C (y i) * X + C (x i)) ^ n * C (z i)).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_pow_le_of_le n natDegree_linear_le).trans ?_
  rw [mul_one]

/-- **The weight on a line of orthogonal heights.** By `rayFormula` at one regular direction
the weight of `H + tK` is a polynomial in `t` of degree at most the relative rank. -/
theorem weightLine_of_orthogonal (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {H K : Finset E → a} (hH : IsOrthogonalHeights R a H) (hK : IsOrthogonalHeights R a K) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ finrank ℝ (relativeSpace R a) ∧
      ∀ t : ℝ, IsFamily R a (heightFamily a (H + t • K)) ∧
        twistedWeight R a (H + t • K) = p.eval (t : ℂ) := by
  obtain ⟨⟨Λ, hΛ⟩, hray⟩ := rayFormula E R a hR ha
  set n := finrank ℝ (relativeSpace R a) with hn
  refine ⟨C ((n.factorial : ℂ)⁻¹) * ∑ P ∈ parabolics R a,
    (C (-(Complex.I * (Λ (K P) : ℂ))) * X + C (-(Complex.I * (Λ (H P) : ℂ)))) ^ n *
      C (theta a P Λ)⁻¹, natDegree_line _ _ _ _ _ n, fun t => ?_⟩
  have hF := isFamily_heightFamily_of_orthogonalHeights R a (orthogonal_line hH hK t)
  refine ⟨hF, ?_⟩
  rw [(hray _ hF).2 Λ hΛ 0 (H + t • K) (fun P _ => (zero_add _).symm), ray]
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_add, eval_X]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- Polynomial functions of a real parameter are closed under finite sums. -/
private lemma poly_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, ∃ p : Polynomial ℂ, ∀ t : ℝ, f i t = p.eval (t : ℂ)) :
    ∃ p : Polynomial ℂ, ∀ t : ℝ, ∑ i ∈ s, f i t = p.eval (t : ℂ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t => by simp⟩
  | insert i s hi ih =>
    obtain ⟨p, hp⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨q, hq⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨p + q, fun t => by rw [Finset.sum_insert hi, hp, hq, eval_add]⟩

/-- **The weight on a line of signed heights.** -/
theorem weightLine : WeightLineStatement.{u} := by
  intro E _ _ _ R a hR ha H K hH hK
  exact weightLine_of_orthogonal hR ha (orthogonal_of_signed hH) (orthogonal_of_signed hK)

/-- The descent side along `U + tV` is a polynomial in `t`. -/
private lemma descentWeight_line {R : Finset E} {a b z : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b) (hba : b ≤ a) {ξ : E}
    (hξ : IsTransverseOffset R b a ξ) {U V : Finset E → a}
    (hU : IsPositiveOrthogonalSet R a (-U)) (hV : IsPositiveOrthogonalSet R a (-V)) :
    ∃ q : Polynomial ℂ, ∀ t : ℝ, descentWeight R b z a ξ (U + t • V) = q.eval (t : ℂ) := by
  obtain ⟨q, hq⟩ := poly_sum (leviSpaces R a) (fun L t => (dDescent b z a L : ℂ) *
    twistedWeight (leviRoots R (descentSection R b z ξ L)) a
      (fun S => (U + t • V) (descentSection R b z ξ L ∪ S))) fun L hL => by
    by_cases hd : dDescent b z a L = 0
    · exact ⟨0, fun t => by simp [hd]⟩
    obtain ⟨hQ, -⟩ := faceSpace_descentSection hR ha hzR hzb hba hξ hL hd
    obtain ⟨r, -, hr⟩ := weightLine_of_orthogonal (isRootSet_leviRoots hR hQ)
      (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
      (H := fun S => U (descentSection R b z ξ L ∪ S))
      (K := fun S => V (descentSection R b z ξ L ∪ S))
      (orthogonal_of_neg_pos (isPositiveOrthogonalSet_face hR hQ hU))
      (orthogonal_of_neg_pos (isPositiveOrthogonalSet_face hR hQ hV))
    exact ⟨C (dDescent b z a L : ℂ) * r, fun t => by
      rw [eval_mul, eval_C, ← (hr t).2]
      rfl⟩
  exact ⟨q, fun t => hq t⟩

/-- `HeightsUnder` is linear in the pair of heights. -/
private lemma heightsUnder_line {R' : Finset E} {b : Submodule ℝ E} {U' V' : Finset E → b}
    {U V : Finset E → a} (hU : HeightsUnder R' R b a U' U) (hV : HeightsUnder R' R b a V' V)
    (t : ℝ) : HeightsUnder R' R b a (U' + t • V') (U + t • V) := by
  intro h hh S hS hsub
  simp only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
    map_smul, hU h hh S hS hsub, hV h hh S hS hsub]

/-- **Descent for matched differences of heights.** Both sides of the descent formula along
`U' + tV'` and `U + tV` are polynomials in `t`; they agree for `t ≥ 0` by
`twistedWeight_eq_sum_descent`, hence everywhere, in particular at `t = -1`. -/
theorem signedDescent : SignedDescentStatement.{u} := by
  intro E _ _ _ R' R b a hR' hb hR ha hba hzR H' H hsig ξ hξ
  obtain ⟨U', V', U, V, hU', hV', hU, hV, hUu, hVu, rfl, rfl⟩ := hsig
  have hzb : centralSpace R' ≤ b := GMFamily.centralSpace_le_of_isLeviSpace hb
  obtain ⟨p, -, hp⟩ := weightLine_of_orthogonal hR' hb (orthogonal_of_neg_pos hU')
    (orthogonal_of_neg_pos hV')
  obtain ⟨q, hq⟩ := descentWeight_line hR ha hzR hzb hba hξ hU hV
  have hpos : ∀ t : ℝ, 0 ≤ t → p.eval (t : ℂ) = q.eval (t : ℂ) := by
    intro t ht
    rw [← (hp t).2, ← hq t]
    exact twistedWeight_eq_sum_descent weightHull WeightProjection.weightProjection hR' hb hR ha
      hba hzR (pos_line hU' hV' ht) (pos_line hU hV ht) (heightsUnder_line hUu hVu t) hξ
  have hpq : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq p q
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m : ℕ => ?_)
    simpa using hpos m m.cast_nonneg
  have h1 := (hp (-1)).2
  have h2 := hq (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, hpq]

/-- **Polynomial continuation of the centralizer weight identity** (Mœglin–Waldspurger,
II.1.5): the weight along a line of signed heights and the descent formula for matched
differences of heights. -/
theorem signedProjection : SignedProjectionStatement.{u} := ⟨weightLine, signedDescent⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
