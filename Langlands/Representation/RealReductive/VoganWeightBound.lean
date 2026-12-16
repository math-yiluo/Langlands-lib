import Langlands.Representation.RealReductive.VoganWeightStep
import Langlands.Representation.RealReductive.VoganWeightFinite
import Mathlib.Data.Fintype.BigOperators

/-! # An upper bound from descent by negative weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.WeightCone
universe u i j
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {I : Type i} {J : Type j}
  [Fintype I] [Fintype J] (a : I → Module.Dual ℝ E) (b : J → Module.Dual ℝ E)

/-- The excess of a linear form over half the sum of positive complementary
weights, measured on a direction `x`. -/
def excess (f : Module.Dual ℝ E) (x : E) : ℝ := f x - gauge b x / 2

theorem gauge_sum (x : E) : gauge (Sum.elim a b) x = gauge a x + gauge b x := by
  simp only [gauge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

private theorem onCones (f : Module.Dual ℝ E) (D : ℝ) :
    OnCones (Sum.elim a b) (fun x => excess b f x - D * (gauge a x + gauge b x)) where
  smul t ht x := by
    unfold excess
    rw [map_smul,smul_eq_mul,(gauge_onCones a).smul _ ht,(gauge_onCones b).smul _ ht]
    ring
  add x y h := by
    unfold excess
    rw [map_add,(gauge_onCones a).add x y (fun i => h (.inl i)),
      (gauge_onCones b).add x y (fun i => h (.inr i))]
    ring

variable {a b} (hp : ∀ x, x ≠ 0 → 0 < gauge a x + gauge b x)

include hp in
theorem bound_of_rays (f : Module.Dual ℝ E) (D : ℝ)
    (h : ∀ x ∈ rays (Sum.elim a b), excess b f x ≤ D) :
    ∀ z, excess b f z ≤ D * (gauge a z + gauge b z) := by
  by_contra! hn
  obtain ⟨z,hz⟩ := hn
  have hg (x : E) (hx : x ≠ 0) : 0 < gauge (Sum.elim a b) x := by
    rw [gauge_sum]; exact hp x hx
  obtain ⟨x,hx,he⟩ := positive_on_ray _ hg (onCones a b f D) ⟨z,sub_pos.mpr hz⟩
  rw [← gauge_sum,gauge_of_mem_rays _ hx,mul_one] at he
  exact (h x hx).not_gt (sub_pos.mp he)

include hp in
/-- A nonempty family of forms admitting the negative shifts at each
positive normalized maximum contains a form bounded by half the sum of
positive complementary weights on every direction. -/
theorem exists_bounded {M : Set (Module.Dual ℝ E)} (hM : M.Nonempty)
    {τ : Equiv.Perm J} (hτ : ∀ i, b (τ i) = - b i)
    (step : ∀ f ∈ M, ∀ D x, Maximizer a b f D x → gauge a x + gauge b x = 1 →
      ∃ T : Finset J, T.Nonempty ∧ (∀ i ∈ T, b i x < 0) ∧ f + ∑ i ∈ T, b i ∈ M) :
    ∃ f ∈ M, ∀ x, f x ≤ gauge b x / 2 := by
  classical
  let R := (finite_rays (Sum.elim a b)).toFinset
  have hr (x : E) : x ∈ R ↔ x ∈ rays (Sum.elim a b) := Set.Finite.mem_toFinset _
  have hu (x : E) (hx : x ∈ R) : gauge a x + gauge b x = 1 :=
    (gauge_sum a b x).symm.trans (gauge_of_mem_rays _ ((hr x).mp hx))
  let Δ := Set.range fun p : Finset J × ↥R => -((∑ i ∈ p.1, b i) p.2)
  have hΔ : Δ.Finite := Set.finite_range _
  let s : ↥M → E → ℝ := fun f => excess b f.val
  have hs (f : ↥M) (x : E) (hx : x ∈ R) (hpos : 0 < s f x)
      (hmax : ∀ y ∈ R, s f y ≤ s f x) : ∃ g : ↥M, PeakStep R Δ (s f) (s g) x := by
    have hm : Maximizer a b f.val (s f x) x := by
      refine ⟨hpos,bound_of_rays hp f.val _ (fun y hy => hmax y ((hr y).mpr hy)),?_⟩
      rw [hu x hx,mul_one]
      rfl
    obtain ⟨T,ht,hn,hg⟩ := step f.val f.property _ x hm (hu x hx)
    refine ⟨⟨_,hg⟩,?_,?_,?_,?_⟩
    · intro y hy
      refine ⟨(T,⟨y,hy⟩),?_⟩
      simp only [s,excess,LinearMap.add_apply]
      ring
    · intro y hy
      have h := (hm.shift hτ hn y).1
      rw [hu y hy,mul_one] at h
      exact h
    · intro y hy
      have h := (hm.shift hτ hn y).2
      rw [hu y hy,mul_one] at h
      exact h
    · have h := hm.strict ht hn
      rw [hu x hx,mul_one] at h
      exact h
  have : Nonempty ↥M := hM.to_subtype
  obtain ⟨f,hf⟩ := exists_nonpositive s hΔ hs
  refine ⟨f.val,f.property,fun x => ?_⟩
  have he := bound_of_rays hp f.val 0 (fun y hy => hf y ((hr y).mpr hy)) x
  rw [zero_mul] at he
  exact sub_nonpos.mp he

end Langlands.RealReductive.VoganLieResolution.WeightCone
