import Langlands.Analysis.ScalarPacketMoments

/-! # Joint eigenvalues detected by diagonal packet moments -/

noncomputable section

set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Analysis

variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ν : Measure X} {v : List ι → E} {g : X → ℂ} {c : ℂ}

/-- The diagonal factor for an operator with eigenvalue `b i` after subtracting `a i`. -/
def packetEigenvalueFactor (a b : ι → ℂ) (i : ι) : ℂ := ↑(‖b i - a i‖ ^ 2 : ℝ)

theorem HasScalarPacketMoments.rescale {p : X → ι → ℂ} {q : ι → ℂ}
    (h : HasScalarPacketMoments ν v g c p q) (t : ℝ) :
    HasScalarPacketMoments ν (fun l => (t : ℂ) ^ l.length • v l) g c
      (fun z i => (t : ℂ) ^ 2 * p z i) (fun i => (t : ℂ) ^ 2 * q i) := by
  intro l
  have prod (b : ι → ℂ) : (l.map fun i => (t : ℂ) ^ 2 * b i).prod =
      ((t : ℂ) ^ l.length * (t : ℂ) ^ l.length) * (l.map b).prod := by
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, pow_right_comm, sq]
  simp only [prod, mul_assoc]
  constructor
  · exact ((h l).1.const_mul _).const_mul _
  · rw [inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal, (h l).2,
        integral_const_mul, integral_const_mul, mul_add, mul_add]

variable [Fintype ι]

private theorem factor_decay {a b : ι → ℂ} {t : ℝ} (ht : 0 < t)
    (hb : b ≠ a) (h : t ^ 2 * ∑ i, ‖b i - a i‖ ^ 2 < 1) :
    ‖1 - ∑ i, (t : ℂ) ^ 2 * packetEigenvalueFactor a b i‖ < 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  have hs : 0 < ∑ j, ‖b j - a j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi)) _⟩
  simp only [packetEigenvalueFactor, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h)]
  exact sub_lt_self _ (mul_pos (pow_pos ht _) hs)

/-- A nonzero pairing with a joint kernel vector detects the atom at precisely
`a`. The differences `D i` have commuting adjoints `B i` on the same space.
The continuous eigenvalues may approach `a` arbitrarily closely. -/
theorem HasScalarPacketMoments.eigenvalues_of_inner_ne_zero
    {a d : ι → ℂ} {b : X → ι → ℂ} {D B : ι → Module.End ℂ E}
    (h : HasScalarPacketMoments ν v g c (fun z => packetEigenvalueFactor a (b z))
      (packetEigenvalueFactor a d))
    (hv : ∀ i l, v (i :: l) = D i (v l))
    (hadj : ∀ i x y, ⟪x, B i y⟫_ℂ = ⟪D i x, y⟫_ℂ)
    (hDD : ∀ i j, Commute (D i) (D j)) (hDB : ∀ i j, Commute (D i) (B j))
    {R : ℝ} (hR : ∀ᵐ z ∂ν, ∑ i, ‖b z i - a i‖ ^ 2 ≤ R)
    (hb : ∀ᵐ z ∂ν, b z ≠ a) {x : E} (hx : ∀ i, D i x = 0) (hne : ⟪x, v []⟫_ℂ ≠ 0) :
    c ≠ 0 ∧ d = a := by
  let M := max R (∑ i, ‖d i - a i‖ ^ 2)
  have hm : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_max_right _ _)
  let t := 1 / (M + 1)
  have ht : 0 < t := by unfold t; positivity
  have hM : t ^ 2 * M < 1 := by
    unfold t
    field_simp
    nlinarith [sq_nonneg M]
  let F (i : ι) := (t : ℂ) • D i
  let G (i : ι) := (t : ℂ) • B i
  let A : Module.End ℂ E := 1 - ∑ i, G i * F i
  have ha (y z : E) : ⟪y, A z⟫_ℂ = ⟪y, z⟫_ℂ - ∑ i, ⟪F i y, F i z⟫_ℂ := by
    simp only [A, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
      Module.End.mul_apply, inner_sub_right, inner_sum, F, G, LinearMap.smul_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hadj]
  have hcomm (i : ι) : Commute (F i) A := by
    refine (Commute.one_right _).sub_right (Commute.sum_right _ _ _ fun j _ => ?_)
    exact ((hDB i j).smul_left _ |>.smul_right _).mul_right
      ((hDD i j).smul_left _ |>.smul_right _)
  have hs (i : ι) (l : List ι) : (t : ℂ) ^ (i :: l).length • v (i :: l) =
      F i ((t : ℂ) ^ l.length • v l) := by
    simp only [List.length_cons, hv, F, LinearMap.smul_apply, map_smul, smul_smul, pow_succ]
  have hp : ∀ᵐ z ∂ν, ‖1 - ∑ i, (t : ℂ) ^ 2 * packetEigenvalueFactor a (b z) i‖ < 1 := by
    filter_upwards [hb, hR] with z hz hr
    exact factor_decay ht hz (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hr.trans (le_max_left _ _)) (sq_nonneg _)) hM)
  obtain ⟨hc, hd⟩ := (h.rescale t).atom_of_inner_ne_zero hs ha hcomm hp (x := x)
    (by simp [F, hx]) (by simpa using hne)
  refine ⟨hc, by_contra fun hda => ?_⟩
  exact (not_lt.mpr hd) (factor_decay ht hda (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)) hM))

/-- Joint eigenvector form for operators `T i` with adjoints `S i`. The
word vectors are obtained by acting with the differences from `a`. -/
theorem HasScalarPacketMoments.atom_of_eigenvector
    {a d : ι → ℂ} {b : X → ι → ℂ} {T S : ι → Module.End ℂ E}
    (h : HasScalarPacketMoments ν v g c (fun z => packetEigenvalueFactor a (b z))
      (packetEigenvalueFactor a d))
    (hv : ∀ i l, v (i :: l) = T i (v l) - a i • v l)
    (hadj : ∀ i x y, ⟪x, S i y⟫_ℂ = ⟪T i x, y⟫_ℂ)
    (hTT : ∀ i j, Commute (T i) (T j)) (hTS : ∀ i j, Commute (T i) (S j))
    {R : ℝ} (hR : ∀ᵐ z ∂ν, ∑ i, ‖b z i - a i‖ ^ 2 ≤ R)
    (hb : ∀ᵐ z ∂ν, b z ≠ a) {x : E} (hx : ∀ i, T i x = a i • x) (hne : ⟪x, v []⟫_ℂ ≠ 0) :
    c ≠ 0 ∧ d = a := by
  have comm {U V : Module.End ℂ E} (hc : Commute U V) (u w : ℂ) :
      Commute (U - u • 1) (V - w • 1) :=
    (hc.sub_right ((Commute.one_right _).smul_right _)).sub_left
      ((Commute.one_left _).smul_left _)
  refine h.eigenvalues_of_inner_ne_zero (D := fun i => T i - a i • 1)
    (B := fun i => S i - conj (a i) • 1) hv ?_ (fun i j => comm (hTT i j) _ _)
    (fun i j => comm (hTS i j) _ _) hR hb (fun i => sub_eq_zero.mpr (hx i)) hne
  intro i y z
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hadj]

end Langlands.Analysis
