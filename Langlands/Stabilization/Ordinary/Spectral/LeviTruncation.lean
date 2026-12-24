import Langlands.Stabilization.Ordinary.Spectral.TailEstimate
import Langlands.Stabilization.Ordinary.Spectral.RecursiveSeparation

/-! # From a full spectral identity to finite proper Levi comparisons -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open Filter
open scoped Classical NNReal Topology SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {B D : ℝ → (V → ℂ) → ℂ} {r C k R : ℝ}

/-- A common finite truncation for all multipliers, including a specified
radius. Only the signed comparison needs to satisfy the global estimate. -/
theorem Envelope.truncate_zero (h : Envelope ρ B C k r)
    (hz : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → HasSum (fun t : ℝ≥0 => B t g) 0)
    (τ : ℝ≥0) (hR : 0 < R) :
    ∃ s : Finset ℝ≥0, τ ∈ s ∧ ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      ∀ U : ℝ, 0 < U → TailBound ρ r R g U →
        ‖∑ t ∈ s, B t g‖ ≤ C * Real.exp (k * N) * U := by
  obtain ⟨S, hS⟩ := h.finite R
  let e : ℝ≥0 ↪ ℝ := ⟨fun x => x.val, Subtype.val_injective⟩
  let s := insert τ (S.preimage e e.injective.injOn)
  refine ⟨s, Finset.mem_insert_self _ _, fun N hN g hg U hU hu => ?_⟩
  have hl : Tendsto (fun q : Finset ℝ≥0 => ∑ t ∈ q, B t g) atTop (𝓝 0) := hz N hN g hg
  have lim := (hl.sub_const (∑ t ∈ s, B t g)).norm
  rw [zero_sub, norm_neg] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop s] with q hq
  change ‖(∑ t ∈ q, B t g) - ∑ t ∈ s, B t g‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub hq]
  refine (norm_sum_le _ _).trans ?_
  let p := (q \ s).map e
  have ht := h.tail R hR N hN g hg U hU hu (p.filter (R < ·))
    (fun _ ht => (Finset.mem_filter.mp ht).2)
  have hp : ∀ t ∈ p, ‖B t g‖ ≠ 0 → R < t := by
    intro t ht hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ht
    by_contra! hle
    have hm : e x ∈ S := hS N hN g hg (e x) x.property hle (norm_ne_zero_iff.mp hn)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hm))
  rw [Finset.sum_filter_of_ne hp] at ht
  simp only [p, Finset.sum_map] at ht
  exact ht

/-- One proper Levi parameter and its finite height expansion on a
positive-dimensional space. -/
structure LeviTerm (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) where
  Y : Type
  [normed : NormedAddCommGroup Y]
  [inner : InnerProductSpace ℝ Y]
  [finite : FiniteDimensional ℝ Y]
  [measurable : MeasurableSpace Y]
  [borel : BorelSpace Y]
  [nontrivial : Nontrivial Y]
  family : LeviFamily ρ r Y
  I : Type
  s : Finset I
  c : I → ℂ
  F : I → 𝓢(Y, ℂ)

attribute [instance] LeviTerm.normed LeviTerm.inner LeviTerm.finite LeviTerm.measurable
  LeviTerm.borel LeviTerm.nontrivial

namespace LeviTerm

def value (T : LeviTerm ρ r) (g : V → ℂ) : ℂ :=
  T.family.atZero T.s T.c (fun i => T.F i) g

def widen (T : LeviTerm ρ r) {r' : ℝ} (h : r ≤ r') : LeviTerm ρ r' where
  Y := T.Y
  family := ⟨T.family.base, fun v => (T.family.bound v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v)), T.family.u, T.family.inj, T.family.symmetry⟩
  I := T.I
  s := T.s
  c := T.c
  F := T.F

theorem value_widen (T : LeviTerm ρ r) {r' : ℝ} (h : r ≤ r') (g : V → ℂ) :
    (T.widen h).value g = T.value g := rfl

end LeviTerm

/-- The expansion can be chosen separately at each nonnegative radius. -/
def LeviExpansion (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) (D : ℝ → (V → ℂ) → ℂ) : Prop :=
  ∀ t : ℝ≥0, ∃ (J : Type) (s : Finset J) (T : J → LeviTerm ρ r),
    ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → D t g = ∑ j ∈ s, (T j).value g

namespace LeviExpansion

theorem widen (h : LeviExpansion ρ r D) {r' : ℝ} (hr : r ≤ r') : LeviExpansion ρ r' D := by
  intro t
  obtain ⟨J, s, T, he⟩ := h t
  exact ⟨J, s, fun j => (T j).widen hr, he⟩

theorem truncate (hd : LeviExpansion ρ r D)
    (h : Envelope ρ (fun t g => B t g - D t g) C k r)
    (hz : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      HasSum (fun t : ℝ≥0 => B t g - D t g) 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    LeviEstimate ρ r k τ B := by
  choose J s T he using hd
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  obtain ⟨p, hτp, he'⟩ := h.truncate_zero hz ⟨τ, hτ⟩ hR
  let e : ℝ≥0 ↪ ℝ := ⟨fun x => x.val, Subtype.val_injective⟩
  let A (j : Σ t, J t) := T j.1 j.2
  refine ⟨p.map e, Finset.mem_map.mpr ⟨⟨τ,hτ⟩, hτp, rfl⟩, ?_, C, Σ t, J t,
    fun j => (A j).Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun j => (A j).I, p.sigma s, fun j => (A j).family,
    fun j => (A j).s, fun j => (A j).c, fun j a => (A j).F a,
    fun j _ a _ => ⟨(A j).F a, fun _ => rfl⟩, ?_⟩
  · intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
    exact a.property
  · intro N hN g hg U hU hu
    have hsum := he' N hN g hg U hU hu
    simp only [Finset.sum_sub_distrib, he _ N hN g hg] at hsum
    rw [Finset.sum_map, Finset.sum_sigma]
    exact hsum

theorem eventually_estimate (hd : LeviExpansion ρ r D)
    (h : Estimate ρ (fun t g => B t g - D t g))
    (hz : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      HasSum (fun t : ℝ≥0 => B t g - D t g) 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᶠ r' : ℝ in atTop, ∃ k : ℝ, 0 < k ∧ LeviEstimate ρ r' k τ B := by
  obtain ⟨C, k, q, hq⟩ := h
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop q] with r' hr hq'
  exact ⟨k, hq.growth, (hd.widen hr).truncate (hq.enlarge le_rfl hq') hz hτ⟩

end LeviExpansion
end Langlands.Stabilization.Ordinary.Spectral.Multiplier
