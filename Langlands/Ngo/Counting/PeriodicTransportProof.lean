import Langlands.Ngo.Counting.PeriodicTransport
import Langlands.Ngo.Counting.LoopNormProof
import Mathlib.Tactic.Group

/-! # Detecting periodic transporters by Frobenius norms -/

namespace Langlands.Ngo.Counting

open Function GroupTheory

universe u v w

/-- Right translation changes the Frobenius coboundary by twisted conjugation. -/
lemma frobeniusCoboundary_mul_right {G : Type u} [Group G] {σ : G ≃* G}
    {T : Type v} [Group T] {ρ : T ≃* T} {i : T →* G}
    (he : ∀ a, i (ρ a) = σ (i a)) {g : G} {z : T} (hz : g⁻¹ * σ g = i z) (d : T) :
    (g * i d)⁻¹ * σ (g * i d) = i (d⁻¹ * z * ρ d) := by
  rw [mul_inv_rev, map_mul, map_mul, map_mul, map_inv, he, ← hz]
  group

private lemma norm_transport {G : Type u} [Group G] {σ : G ≃* G} {T : Type v} [CommGroup T]
    {ρ : T ≃* T} {i : T →* G} (he : ∀ a, i (ρ a) = σ (i a)) (g : G) (a : T)
    (h : g⁻¹ * σ g = i a) (n : ℕ) : i (frobeniusNorm ρ a n) = g⁻¹ * σ^[n] g := by
  induction n with
  | zero => simp [frobeniusNorm]
  | succ n ih =>
    rw [frobeniusNorm, map_mul, he, ih, ← h, map_mul, map_inv, iterate_succ_apply']
    group

/-- The correction can be chosen inside the kernel itself. -/
theorem periodicTransport : PeriodicTransportStatement.{u,v,w} := by
  intro G _ σ T _ ρ i hi he P _ s φ hsur hφ hp hl g z hz
  rw [(loopNorm T P ρ s φ hsur hφ hp hl).1 (φ z)]
  constructor
  · rintro ⟨a, n, ha, hn, hnorm, _⟩
    have hk : z * a⁻¹ ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ha, mul_inv_cancel]
    obtain ⟨d, hd, hd'⟩ := hl 1 Nat.one_pos _ hk
    change z * a⁻¹ * ρ d = d at hd'
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul] at hd'
    have heq : d⁻¹ * z * ρ d = a := by
      rw [mul_assoc, hd', inv_mul_cancel_left]
    have ht := frobeniusCoboundary_mul_right he hz d
    rw [heq] at ht
    have hn' := norm_transport he _ _ ht n
    rw [hnorm, map_one, eq_comm, inv_mul_eq_one] at hn'
    exact ⟨d, hd, n, hn, hn'.symm⟩
  · rintro ⟨d, hd, n, hn, hper⟩
    have ht := norm_transport he _ _ (frobeniusCoboundary_mul_right he hz d) n
    rw [hper.eq, inv_mul_cancel] at ht
    have heq := hi (ht.trans (map_one i).symm)
    refine ⟨d⁻¹ * z * ρ d, n, ?_, hn, heq, periodic_of_frobeniusNorm _ _ _ heq⟩
    rw [map_mul, map_mul, map_inv, hφ, show φ d = 1 from hd, map_one, inv_one, one_mul, mul_one]

end Langlands.Ngo.Counting
