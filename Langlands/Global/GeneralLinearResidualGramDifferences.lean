import Langlands.Global.GeneralLinearResidualIntervalGramSpan

/-! # Removing translation eigenkernels from an evaluated Gram form -/
noncomputable section
open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {A : Prop}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

private theorem interval_char_norm (C : HeightIntervalChart b) (u : Y) (x : C.Centre) :
    ‖heightShiftCharacter u (C.parameter x)‖ = ‖heightShiftCharacter u (C.parameter 0)‖ := by
  simp only [heightShiftCharacter, Complex.norm_exp, Complex.neg_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, HeightIntervalChart.parameter]

/-- Independent translations of the two arguments preserve the interval span. -/
theorem translate_mem_intervalGramSpan {G : K} (h : G ∈ intervalGramSpan b A) (u w : Y) :
    (fun y z => G (y + u) (z + w)) ∈ intervalGramSpan b A := by
  obtain ⟨ι, _, T, hT, he⟩ := h
  let m (i : ι) (x : (T i).C.Centre) := conj (heightShiftCharacter u ((T i).C.parameter x)) *
    heightShiftCharacter w (((T i).C.reorder (T i).e).parameter x)
  have hi (i) : Integrable (fun x => (T i).K x * m i x) Measure.addHaar := by
    apply (T i).hK.mul_bdd (c := ‖m i 0‖)
    · have hc (a : Y) : Continuous (heightShiftCharacter a) := by unfold heightShiftCharacter; fun_prop
      exact (((hc u).comp (T i).C.continuous_parameter).star.mul
        ((hc w).comp ((T i).C.reorder (T i).e).continuous_parameter)).aestronglyMeasurable
    · filter_upwards with x
      simp only [m, norm_mul, Complex.norm_conj, interval_char_norm _ u x,
        interval_char_norm ((T i).C.reorder (T i).e) w x]
      exact le_rfl
  let U (i : ι) : IntervalGramTerm b := ⟨(T i).C, (T i).e, fun x => (T i).K x * m i x, hi i⟩
  refine ⟨ι, inferInstance, U, hT, fun y z => ?_⟩
  dsimp only
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold IntervalGramTerm.entry
  apply integral_congr_ae
  filter_upwards with x
  simp only [U, m, heightShiftCharacter_add, Pi.mul_apply, map_mul]
  ring

/-- Action on the Gram kernel induced by subtracting a scalar multiple of a
family from its translate by `u`. -/
def gramDifference (u : Y) (c : ℂ) : K →ₗ[ℂ] K where
  toFun G y z := (G (y + u) (z + u) - conj c * G y (z + u)) - c * (G (y + u) z - conj c * G y z)
  map_add' G H := by funext y z; simp only [Pi.add_apply]; ring
  map_smul' a G := by funext y z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem gramDifference_mem {G : K} (h : G ∈ intervalGramSpan b A) (u : Y) (c : ℂ) :
    gramDifference u c G ∈ intervalGramSpan b A := by
  let W := intervalGramSpan b A
  have hw := W.sub_mem (W.sub_mem (translate_mem_intervalGramSpan h u u)
    (W.smul_mem (conj c) (translate_mem_intervalGramSpan h 0 u))) (W.smul_mem c
      (W.sub_mem (translate_mem_intervalGramSpan h u 0) (W.smul_mem (conj c) h)))
  simp only [add_zero] at hw
  exact hw

/-- The kernel has a shift eigenvalue in one of its two arguments which
separates it from the putative evaluation at `s`. -/
def HasSeparatingShift (s : Z) (G : K) : Prop :=
  ∃ u c, heightShiftCharacter u s ≠ c ∧
    ((∀ y z, G (y + u) z = conj c * G y z) ∨ (∀ y z, G y (z + u) = c * G y z))

variable {s : Fin b → ℂ} {G : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

theorem HasSeparatingShift.smul (h : HasSeparatingShift s G) (a : ℂ) :
    HasSeparatingShift s (a • G) := by
  obtain ⟨u, c, hn, H⟩ := h
  refine ⟨u, c, hn, ?_⟩
  rcases H with H | H
  · left; intro y z; simp only [Pi.smul_apply, smul_eq_mul, H]; ring
  · right; intro y z; simp only [Pi.smul_apply, smul_eq_mul, H]; ring

theorem HasSeparatingShift.difference (h : HasSeparatingShift s G) (a : Y) (q : ℂ) :
    HasSeparatingShift s (gramDifference a q G) := by
  obtain ⟨u, c, hn, H⟩ := h
  refine ⟨u, c, hn, ?_⟩
  rcases H with H | H
  · left; intro y z
    simp only [gramDifference, LinearMap.coe_mk, AddHom.coe_mk, add_right_comm y u a, H]
    ring
  · right; intro y z
    simp only [gramDifference, LinearMap.coe_mk, AddHom.coe_mk, add_right_comm z u a, H]
    ring

theorem HasSeparatingShift.kill (h : HasSeparatingShift s G) :
    ∃ u c, heightShiftCharacter u s ≠ c ∧ gramDifference u c G = 0 := by
  obtain ⟨u, c, hn, H⟩ := h
  refine ⟨u, c, hn, ?_⟩
  funext y z
  rcases H with H | H <;>
    simp only [gramDifference, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, H] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem gramDifference_inner (v : Y → E) (u : Y) (c : ℂ) :
    gramDifference u c (fun y z => ⟪v y, v z⟫_ℂ) =
      fun y z => ⟪v (y + u) - c • v y, v (z + u) - c • v z⟫_ℂ := by
  funext y z
  simp only [gramDifference, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_sub_left,
    inner_smul_left, inner_smul_right]

/-- Apply one difference for each exceptional kernel. The evaluating vector
can be renormalized after every step. -/
theorem evaluation_of_separating_shifts {ι : Type*} (I : Finset ι) (J : ι → K)
    (hJ : ∀ i ∈ I, HasSeparatingShift s (J i)) (v : Y → E) (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) - ∑ i ∈ I, J i ∈ intervalGramSpan b A) :
    ∃ (V : Y → E) (x : E), (∀ y, ⟪x, V y⟫_ℂ = heightShiftCharacter y s) ∧ HasIntervalGramExpansion V A := by
  classical
  induction I using Finset.induction_on generalizing J v w with
  | empty =>
    rw [Finset.sum_empty, sub_zero] at hG
    exact ⟨v, w, hp, hG⟩
  | @insert i I hi ih =>
    obtain ⟨u, c, hn, he⟩ := (hJ i (Finset.mem_insert_self _ _)).kill
    refine ih (fun j => gramDifference u c (J j))
      (fun j hj => (hJ j (Finset.mem_insert_of_mem hj)).difference u c)
      (fun y => v (y + u) - c • v y) (conj ((heightShiftCharacter u s - c)⁻¹) • w) ?_ ?_
    · intro y
      rw [inner_smul_left, starRingEnd_self_apply, inner_sub_right, inner_smul_right, hp, hp,
        heightShiftCharacter_add, Pi.mul_apply, mul_comm (heightShiftCharacter y s), ← sub_mul,
        inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)]
    · have h := gramDifference_mem hG u c
      rw [Finset.sum_insert hi, map_sub, map_add, he, zero_add, map_sum, gramDifference_inner] at h
      exact h

/-- The interval span enlarged by finite sums separated from `s` by shifts. -/
def evaluatedGramSpan (s : Z) (A : Prop) : Submodule ℂ K :=
  intervalGramSpan b A ⊔ Submodule.span ℂ (Set.range fun g : {g : K // HasSeparatingShift s g} => g.val)

theorem intervalGramSpan_le_evaluated (s : Z) (A : Prop) :
    intervalGramSpan b A ≤ evaluatedGramSpan s A := le_sup_left

theorem HasSeparatingShift.mem (h : HasSeparatingShift s G) (A : Prop) :
    G ∈ evaluatedGramSpan s A :=
  (le_sup_right : Submodule.span ℂ
    (Set.range fun g : {g : K // HasSeparatingShift s g} => g.val) ≤ evaluatedGramSpan s A)
      (Submodule.subset_span ⟨⟨G, h⟩, rfl⟩)

theorem of_mem_evaluatedGramSpan {v : Y → E} (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) ∈ evaluatedGramSpan s A)
    {P : Z → Prop} (hA : A → ∀ e : Equiv.Perm (Fin b), P (fun i => (intervalExponent b (e i) : ℂ))) :
    P s := by
  obtain ⟨B, hB, L, hL, he⟩ := Submodule.mem_sup.mp hG
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  let J (g : {g : K // HasSeparatingShift s g}) := c g • g.val
  have hm : (fun y z => ⟪v y, v z⟫_ℂ) - ∑ g ∈ c.support, J g ∈ intervalGramSpan b A := by
    rw [← he]
    change B + (∑ g ∈ c.support, J g) - _ ∈ _
    rwa [add_sub_cancel_right]
  obtain ⟨V, x, hx, hV⟩ := evaluation_of_separating_shifts c.support J
    (fun g _ => g.property.smul (c g)) v w hp hm
  exact (hV.bound.majorant hA).of_pairing x hx

end Langlands.Global.GeneralLinearResidual
