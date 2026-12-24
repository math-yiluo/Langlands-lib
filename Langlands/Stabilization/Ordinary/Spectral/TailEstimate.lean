import Langlands.Stabilization.Ordinary.Spectral.HermitianStrip

/-! The multiplier estimate in terms of bounded invariant tests and finite tails. -/

noncomputable section
set_option autoImplicit false

open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {B D : ℝ → (V → ℂ) → ℂ} {C k r R U N : ℝ} {g : V → ℂ}

/-- An upper bound for the transform on the indicated Hermitian strip. -/
def TailBound (ρ : W →* V ≃ₗᵢ[ℝ] V) (r R : ℝ) (g : V → ℂ) (U : ℝ) : Prop :=
  ∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ U

theorem TailBound.restrict {r' : ℝ} (h : TailBound ρ r R g U) (hr : r' ≤ r) :
    TailBound ρ r' R g U := by
  intro y hy
  exact h ⟨y.z, fun v => (y.bound v).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg v)),
    y.hermitian⟩ hy

/-- `B t g` is the evaluation at radius `t` on a test multiplied by `g`.
The finite truncation set can depend on the original test and the cutoff. -/
structure Envelope (ρ : W →* V ≃ₗᵢ[ℝ] V) (B : ℝ → (V → ℂ) → ℂ) (C k r : ℝ) : Prop where
  cost : 0 ≤ C
  growth : 0 < k
  width : 0 ≤ r
  finite : ∀ R : ℝ, ∃ s : Finset ℝ, ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ t : ℝ, 0 ≤ t → t ≤ R → B t g ≠ 0 → t ∈ s
  tail : ∀ R : ℝ, 0 < R → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ U : ℝ, 0 < U → TailBound ρ r R g U → ∀ s : Finset ℝ, (∀ t ∈ s, R < t) →
      ∑ t ∈ s, ‖B t g‖ ≤ C * Real.exp (k * N) * U

def Estimate (ρ : W →* V ≃ₗᵢ[ℝ] V) (B : ℝ → (V → ℂ) → ℂ) : Prop :=
  ∃ C k r : ℝ, Envelope ρ B C k r

namespace Envelope

theorem abs_sum (h : Envelope ρ B C k r) (hR : 0 < R) (hN : 0 < N)
    (hg : BoundedTest ρ N g) (hU : 0 < U) (hu : TailBound ρ r R g U) :
    Summable (fun t : Set.Ioi R => ‖B t.val g‖) ∧
      ∑' t : Set.Ioi R, ‖B t.val g‖ ≤ C * Real.exp (k * N) * U := by
  have hf : ∀ s : Finset (Set.Ioi R), ∑ t ∈ s, ‖B t.val g‖ ≤ C * Real.exp (k * N) * U := by
    intro s
    have hs := h.tail R hR N hN g hg U hU hu (s.map (Function.Embedding.subtype _)) (by
      intro t ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ht
      exact x.property)
    rw [Finset.sum_map] at hs
    exact hs
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hf,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hf⟩

theorem enlarge {k' r' : ℝ} (h : Envelope ρ B C k r) (hk : k ≤ k') (hr : r ≤ r') :
    Envelope ρ B C k' r' := by
  refine ⟨h.cost, h.growth.trans_le hk, h.width.trans hr, h.finite, ?_⟩
  intro R hR N hN g hg U hU hu s hs
  refine (h.tail R hR N hN g hg U hU (hu.restrict hr) s hs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hN.le)) h.cost) hU.le

theorem add {C' : ℝ} (h : Envelope ρ B C k r) (d : Envelope ρ D C' k r) :
    Envelope ρ (fun t g => B t g + D t g) (C + C') k r := by
  refine ⟨add_nonneg h.cost d.cost, h.growth, h.width, ?_, ?_⟩
  · intro R
    obtain ⟨s, hs⟩ := h.finite R
    obtain ⟨u, hu⟩ := d.finite R
    refine ⟨s ∪ u, fun N hN g hg t ht ht' hne => Finset.mem_union.mpr ?_⟩
    by_cases hb : B t g = 0
    · exact .inr (hu N hN g hg t ht ht' (by simpa only [hb, zero_add] using hne))
    · exact .inl (hs N hN g hg t ht ht' hb)
  · intro R hR N hN g hg U hU hu s hs
    refine (Finset.sum_le_sum fun t _ => norm_add_le (B t g) (D t g)).trans ?_
    rw [Finset.sum_add_distrib, add_mul, add_mul]
    exact add_le_add (h.tail R hR N hN g hg U hU hu s hs) (d.tail R hR N hN g hg U hU hu s hs)

theorem scale (h : Envelope ρ B C k r) (a : ℂ) :
    Envelope ρ (fun t g => a * B t g) (‖a‖ * C) k r := by
  refine ⟨mul_nonneg (norm_nonneg _) h.cost, h.growth, h.width, ?_, ?_⟩
  · intro R
    obtain ⟨s, hs⟩ := h.finite R
    exact ⟨s, fun N hN g hg t ht ht' ne =>
      hs N hN g hg t ht ht' (fun e => ne (by rw [e, mul_zero]))⟩
  · intro R hR N hN g hg U hU hu s hs
    simpa only [norm_mul, ← Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left (h.tail R hR N hN g hg U hU hu s hs) (norm_nonneg a)

end Envelope

namespace Estimate

theorem add (hb : Estimate ρ B) (hd : Estimate ρ D) :
    Estimate ρ (fun t g => B t g + D t g) := by
  obtain ⟨C, k, r, h⟩ := hb
  obtain ⟨C', k', r', d⟩ := hd
  exact ⟨_, max k k', max r r', (h.enlarge (le_max_left _ _) (le_max_left _ _)).add
    (d.enlarge (le_max_right _ _) (le_max_right _ _))⟩

theorem scale (hb : Estimate ρ B) (a : ℂ) : Estimate ρ (fun t g => a * B t g) := by
  obtain ⟨C, k, r, h⟩ := hb
  exact ⟨_, _, _, h.scale a⟩

theorem sub (hb : Estimate ρ B) (hd : Estimate ρ D) :
    Estimate ρ (fun t g => B t g - D t g) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hb.add (hd.scale (-1))

theorem sum {J : Type*} (s : Finset J) (A : J → ℝ → (V → ℂ) → ℂ)
    (h : ∀ j ∈ s, Estimate ρ (A j)) :
    Estimate ρ (fun t g => ∑ j ∈ s, A j t g) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, 0, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
    · exact fun _ => ⟨∅, by simp⟩
    · simp
  | @insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hj]
    exact h.1.add (ih h.2)

end Estimate
end Langlands.Stabilization.Ordinary.Spectral.Multiplier
