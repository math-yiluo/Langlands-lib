import Langlands.Representation.RealReductive.VoganWeightGauge

/-! # The effect of a negative weight shift on a maximal inequality -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.WeightCone
universe u i j
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {I : Type i} {J : Type j}
  (a : I → Module.Dual ℝ E) (b : J → Module.Dual ℝ E)

private theorem max_add (p q : ℝ) : max (p+q) 0 ≤ max p 0 + max q 0 :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem gauge_add_le [Fintype I] (x z : E) : gauge a (x+z) ≤ gauge a x + gauge a z := by
  unfold gauge
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [map_add]; exact max_add _ _

private theorem scale_negative {T : Finset J} {x : E} (hx : ∀ i ∈ T, b i x < 0) (z : E) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i ∈ T, b i (r • x + z) ≤ 0 := by
  let m (i : J) := max (b i z / (-b i x)) 0
  have hm (i : J) (_ : i ∈ T) : 0 ≤ m i := le_max_right _ _
  refine ⟨∑ i ∈ T, m i,Finset.sum_nonneg hm,?_⟩
  intro i hi
  have h : b i z / (-b i x) ≤ ∑ j ∈ T, m j :=
    (le_max_left _ _).trans (Finset.single_le_sum hm hi)
  rw [div_le_iff₀ (neg_pos.mpr (hx i hi)),mul_neg] at h
  rw [map_add,map_smul,smul_eq_mul]
  linarith

variable {τ : Equiv.Perm J} (hτ : ∀ i, b (τ i) = - b i) [Fintype J]

include hτ in
private theorem paired_loss {T : Finset J} {x z : E} (hx : ∀ i ∈ T, b i x < 0)
    {r : ℝ} (hr : 0 ≤ r) (hxz : ∀ i ∈ T, b i (r • x + z) ≤ 0) :
    gauge b (r • x + z) + 2 * (∑ i ∈ T, max (b i z) 0) ≤ r * gauge b x + gauge b z := by
  classical
  let L (i : J) := max (b i (r • x)) 0 + max (b i z) 0 - max (b i (r • x + z)) 0
  have hL (i : J) : 0 ≤ L i := by
    unfold L
    rw [map_add]
    exact sub_nonneg.mpr (max_add _ _)
  have hneg (i : J) : L (τ i) = L i := by
    simp only [L,hτ,LinearMap.neg_apply,map_add,← neg_add]
    linarith [max_zero_sub_max_neg_zero_eq_self (b i (r • x)),
      max_zero_sub_max_neg_zero_eq_self (b i z),
      max_zero_sub_max_neg_zero_eq_self (b i (r • x) + b i z)]
  have hd : Disjoint T (T.image τ) := by
    rw [Finset.disjoint_left]
    intro i hi ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
    have h := hx _ hi
    rw [hτ,LinearMap.neg_apply] at h
    exact (neg_pos.mpr (hx _ hk)).not_ge h.le
  have he : ∑ i ∈ T, L i = ∑ i ∈ T, max (b i z) 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : b i (r • x) ≤ 0 := by
      rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr (hx i hi).le
    dsimp only [L]
    rw [max_eq_right hi',max_eq_right (hxz i hi),zero_add,sub_zero]
  have hl : ∑ i ∈ T ∪ T.image τ, L i ≤ ∑ i, L i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hL i)
  rw [Finset.sum_union hd,Finset.sum_image τ.injective.injOn] at hl
  simp only [hneg,he] at hl
  have hsum : ∑ i, L i = r * gauge b x + gauge b z - gauge b (r • x + z) := by
    rw [← (gauge_onCones b).smul r hr]
    simp only [L,Finset.sum_sub_distrib,Finset.sum_add_distrib,gauge]
  linarith

variable [Fintype I]

/-- A direction attaining an upper bound for the excess of a linear form
above half the complementary gauge. -/
structure Maximizer (a : I → Module.Dual ℝ E) (b : J → Module.Dual ℝ E)
    (f : Module.Dual ℝ E) (D : ℝ) (x : E) : Prop where
  pos : 0 < D
  bound : ∀ z, f z - gauge b z / 2 ≤ D * (gauge a z + gauge b z)
  attain : f x - gauge b x / 2 = D * (gauge a x + gauge b x)

variable {a b} {f : Module.Dual ℝ E} {D : ℝ} {x : E} {T : Finset J}

include hτ in
/-- Adding negative weights preserves the bound. Any equality for the new
linear form was already an equality before the shift. -/
theorem Maximizer.shift (h : Maximizer a b f D x) (hx : ∀ i ∈ T, b i x < 0) (z : E) :
    (f + ∑ i ∈ T, b i) z - gauge b z / 2 ≤ D * (gauge a z + gauge b z) ∧
    ((f + ∑ i ∈ T, b i) z - gauge b z / 2 = D * (gauge a z + gauge b z) →
      f z - gauge b z / 2 = D * (gauge a z + gauge b z)) := by
  obtain ⟨r,hr,hrz⟩ := scale_negative b hx z
  let M := ∑ i ∈ T, max (b i z) 0
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have he : ∑ i ∈ T, b i z ≤ M := Finset.sum_le_sum fun _ _ => le_max_left _ _
  have hb : gauge b (r • x + z) + 2 * M ≤ r * gauge b x + gauge b z := paired_loss b hτ hx hr hrz
  have ha := gauge_add_le a (r • x) z
  rw [(gauge_onCones a).smul r hr] at ha
  have hu := h.bound (r • x + z)
  rw [map_add,map_smul,smul_eq_mul] at hu
  have hstep : f z - gauge b z / 2 + M + D * (2 * M) ≤ D * (gauge a z + gauge b z) := by
    linarith only [hu,hb,mul_le_mul_of_nonneg_left hb h.pos.le,
      mul_le_mul_of_nonneg_left ha h.pos.le,congrArg (r * ·) h.attain]
  rw [LinearMap.add_apply,LinearMap.sum_apply]
  constructor
  · linarith [mul_nonneg h.pos.le hm]
  · intro ht
    have hm' : M ≤ 0 := by
      by_contra! hm'
      linarith [mul_pos h.pos hm']
    linarith [h.bound z]

theorem Maximizer.strict (h : Maximizer a b f D x) (ht : T.Nonempty)
    (hx : ∀ i ∈ T, b i x < 0) :
    (f + ∑ i ∈ T, b i) x - gauge b x / 2 < D * (gauge a x + gauge b x) := by
  rw [LinearMap.add_apply,LinearMap.sum_apply,← h.attain]
  exact sub_lt_sub_right (add_lt_of_neg_right _ (Finset.sum_neg hx ht)) _

end Langlands.RealReductive.VoganLieResolution.WeightCone
