import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Detecting an atom from scalar packet moments -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace Topology ComplexConjugate

namespace Langlands.Analysis

variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The diagonal Gram formula for all finite words in a family of operators.
`g` is the continuous density, `c` the atomic coefficient, and `p` and `q`
are the respective scalar factors for one more letter of the word. -/
def HasScalarPacketMoments (ν : Measure X) (v : List ι → E) (g : X → ℂ) (c : ℂ)
    (p : X → ι → ℂ) (q : ι → ℂ) : Prop :=
  ∀ l : List ι, Integrable (fun x => (l.map (p x)).prod * g x) ν ∧
    ⟪v l, v l⟫_ℂ = (∫ x, (l.map (p x)).prod * g x ∂ν) + (l.map q).prod * c

variable [Fintype ι] {ν : Measure X} {v : List ι → E} {g : X → ℂ} {c : ℂ}
    {p : X → ι → ℂ} {q : ι → ℂ}
    {D : ι → Module.End ℂ E} {A : Module.End ℂ E}

/-- Passing to powers of the symmetric operator with quadratic form
`‖y‖² - ∑ i, ‖D i y‖²` multiplies the density and the atomic coefficient by
the corresponding powers of the scalar symbol. -/
theorem HasScalarPacketMoments.pow (h : HasScalarPacketMoments ν v g c p q)
    (hv : ∀ i l, v (i :: l) = D i (v l))
    (ha : ∀ x y, ⟪x, A y⟫_ℂ = ⟪x, y⟫_ℂ - ∑ i, ⟪D i x, D i y⟫_ℂ)
    (hcomm : ∀ i, Commute (D i) A) (n : ℕ) (l : List ι) :
    Integrable (fun x => (1 - ∑ i, p x i) ^ n * ((l.map (p x)).prod * g x)) ν ∧
    ⟪v l, (A ^ n) (v l)⟫_ℂ =
      (∫ x, (1 - ∑ i, p x i) ^ n * ((l.map (p x)).prod * g x) ∂ν) +
        (1 - ∑ i, q i) ^ n * ((l.map q).prod * c) := by
  induction n generalizing l with
  | zero => simpa using h l
  | succ n ih =>
    let F (k : List ι) (x : X) := (1 - ∑ i, p x i) ^ n * ((k.map (p x)).prod * g x)
    let C (k : List ι) := (1 - ∑ i, q i) ^ n * ((k.map q).prod * c)
    have step (a : ι → ℂ) (u : ℂ) :
        (1 - ∑ i, a i) ^ (n + 1) * ((l.map a).prod * u) =
          (1 - ∑ i, a i) ^ n * ((l.map a).prod * u) -
          ∑ i, (1 - ∑ j, a j) ^ n * (((i :: l).map a).prod * u) := by
      simp only [List.map_cons, List.prod_cons, pow_succ, mul_assoc, sub_mul, one_mul,
        mul_sub, Finset.sum_mul, Finset.mul_sum]
    have he : (fun x => (1 - ∑ i, p x i) ^ (n + 1) * ((l.map (p x)).prod * g x)) =
        fun x => F l x - ∑ i, F (i :: l) x := funext fun x => step (p x) (g x)
    have hi (k : List ι) : Integrable (F k) ν := (ih k).1
    have hs : Integrable (fun x => ∑ i, F (i :: l) x) ν :=
      integrable_finsetSum _ fun i _ => hi _
    have ha' (i : ι) : ⟪D i (v l), D i ((A ^ n) (v l))⟫_ℂ =
        (∫ x, F (i :: l) x ∂ν) + C (i :: l) := by
      rw [show D i ((A ^ n) (v l)) = (A ^ n) (D i (v l)) from
        DFunLike.congr_fun ((hcomm i).pow_right n).eq _, ← hv]
      exact (ih _).2
    rw [he]
    refine ⟨(hi l).sub hs, ?_⟩
    rw [pow_succ', Module.End.mul_apply, ha, (ih l).2, integral_sub (hi l) hs,
      integral_finsetSum _ (fun i _ => hi _), step q c]
    simp_rw [ha']
    rw [Finset.sum_add_distrib]
    dsimp only [C, F]
    ring

/-- Strict decay away from the atomic term rules out a nonorthogonal joint
kernel vector unless the atom has nonzero coefficient and survives the powers. -/
theorem HasScalarPacketMoments.atom_of_inner_ne_zero (h : HasScalarPacketMoments ν v g c p q)
    (hv : ∀ i l, v (i :: l) = D i (v l))
    (ha : ∀ x y, ⟪x, A y⟫_ℂ = ⟪x, y⟫_ℂ - ∑ i, ⟪D i x, D i y⟫_ℂ)
    (hcomm : ∀ i, Commute (D i) A)
    (hp : ∀ᵐ x ∂ν, ‖1 - ∑ i, p x i‖ < 1)
    {x : E} (hx : ∀ i, D i x = 0) (hne : ⟪x, v []⟫_ℂ ≠ 0) :
    c ≠ 0 ∧ 1 ≤ ‖1 - ∑ i, q i‖ := by
  have hsym : A.IsSymmetric := by
    intro y z
    rw [← inner_conj_symm, ha, map_sub, map_sum, ha]
    simp only [inner_conj_symm]
  have he (n : ℕ) : ⟪x, (A ^ n) (v [])⟫_ℂ = ⟪x, v []⟫_ℂ := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, ha, hx, inner_zero_left,
        Finset.sum_const_zero, sub_zero, ih]
  let P (z : X) := 1 - ∑ i, p z i
  let Q := 1 - ∑ i, q i
  have hpow (n : ℕ) : Integrable (fun z => P z ^ n * g z) ν ∧
      ⟪v [], (A ^ n) (v [])⟫_ℂ = (∫ z, P z ^ n * g z ∂ν) + Q ^ n * c := by
    simpa only [P, Q, List.map_nil, List.prod_nil, one_mul] using h.pow hv ha hcomm n []
  have hg : Integrable g ν := by simpa using (h []).1
  have hlim : Tendsto (fun n : ℕ => ∫ z, P z ^ n * g z ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero X ℂ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (fun n => (hpow n).1.aestronglyMeasurable) hg.norm ?_ ?_
    · intro n
      filter_upwards [hp] with z hz
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
    · filter_upwards [hp] with z hz
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).mul_const (g z)
  by_contra! hbad
  have hq : Tendsto (fun n : ℕ => Q ^ n * c) atTop (𝓝 0) := by
    by_cases hc : c = 0
    · simp [hc]
    · simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hbad hc)).mul_const c
  have hl : Tendsto (fun n : ℕ => ⟪v [], (A ^ n) (v [])⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [fun n => (hpow n).2]
    simpa only [add_zero] using hlim.add hq
  have hnorm : Tendsto (fun n : ℕ => ‖(A ^ n) (v [])‖) atTop (𝓝 0) := by
    have h2 := ((Complex.continuous_re.tendsto 0).comp hl).comp (show Tendsto (fun n : ℕ => n + n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id)
    have hsq (n : ℕ) : (⟪v [], (A ^ (n + n)) (v [])⟫_ℂ).re = ‖(A ^ n) (v [])‖ ^ 2 := by
      rw [pow_add, Module.End.mul_apply, ← hsym.pow n, @norm_sq_eq_re_inner ℂ]
      rfl
    simpa only [Function.comp_def, hsq, Real.sqrt_sq (norm_nonneg _), Complex.zero_re,
      Real.sqrt_zero] using h2.sqrt
  have ht := (tendsto_const_nhds (x := ‖x‖)).mul hnorm
  have hzero : ‖⟪x, v []⟫_ℂ‖ ≤ ‖x‖ * 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n => ?_)
    rw [← he n]
    exact norm_inner_le_norm _ _
  exact hne (norm_le_zero_iff.mp (by simpa using hzero))

end Langlands.Analysis
