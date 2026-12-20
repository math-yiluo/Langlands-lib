import Langlands.Endoscopy.Weighted.JordanSupport

/-! # Proof of the support calculation along a twisted Jordan orbit -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Filter Topology

universe u v w

variable {G : Type u} {X : Type v} {H : Type w} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {B : TwistedSpace G X} {U : TwistedUnit B} {i : G →* H} {j : X → H}
  {p m : ℕ} {δ η : X} {u : G}

private theorem test_ne_iff (U : TwistedUnit B) (ξ : X) :
    U.test B ξ ≠ 0 ↔ ∃ a ∈ U.K, B.left a U.origin = ξ := by
  classical
  simp [TwistedUnit.test, Set.indicator]

private theorem test_left_iff (hη : U.test B η ≠ 0) (g : G) :
    U.test B (B.left g η) ≠ 0 ↔ g ∈ U.K := by
  obtain ⟨a, ha, rfl⟩ := (test_ne_iff U η).mp hη
  rw [test_ne_iff, ← B.mul_left]
  constructor
  · rintro ⟨b, hb, h⟩
    have he : b = g * a := (B.left_bijective U.origin).1 h
    rw [he] at hb
    simpa using U.K.mul_mem hb (U.K.inv_mem ha)
  · exact fun hg => ⟨_, U.K.mul_mem hg ha, rfl⟩

private theorem ad_mem (hη : U.test B η ≠ 0) (k : G) (hk : k ∈ U.K) :
    B.ad η k ∈ U.K := by
  rw [← test_left_iff hη, ← B.right_eq_left_ad]
  obtain ⟨a, ha, rfl⟩ := (test_ne_iff U η).mp hη
  have hr : B.right U.origin k ∈ (fun b => B.left b U.origin) '' (U.K : Set G) := by
    rw [U.normalizes]
    exact ⟨k, hk, rfl⟩
  obtain ⟨b, hb, he⟩ := hr
  change B.left b U.origin = B.right U.origin k at he
  rw [B.commute, ← he, ← B.mul_left]
  exact (test_ne_iff _ _).mpr ⟨_, U.K.mul_mem ha hb, rfl⟩

/-- Two coprime powers in a subgroup suffice, and openness supplies a power of `p`. -/
private theorem mem_of_pow (U : TwistedUnit B) (hu : IsTopUnipotent p u)
    (hpm : p.Coprime m) (hm : u ^ m ∈ U.K) : u ∈ U.K := by
  obtain ⟨n, hn⟩ := (hu.eventually (U.isOpen.eventually_mem U.K.one_mem)).exists
  obtain ⟨a, b, he⟩ := (hpm.pow_left n).isCoprime
  have hh := U.K.mul_mem (U.K.zpow_mem hn a) (U.K.zpow_mem hm b)
  change (u ^ (p ^ n)) ^ a * (u ^ m) ^ b ∈ U.K at hh
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
    mul_comm _ a, mul_comm _ b, he, zpow_one] at hh
  exact hh

private theorem finite_pow (r : TwistedRealization B i j)
    (h : IsTwistedJordan p B j δ η u) (hm : j η ^ m = 1) :
    j δ ^ m = i (u ^ m) := by
  have hc : Commute (i u) (j η) := by
    show i u * j η = j η * i u
    rw [← r.left, ← r.right, h.commute]
  rw [h.factor, r.left, hc.mul_pow, hm, mul_one, map_pow]

private theorem pow_in_coset (r : TwistedRealization B i j)
    (hη : U.test B η ≠ 0) (g : G) (hg : g ∈ U.K) (n : ℕ) :
    ∃ k ∈ U.K, j (B.left g η) ^ n = i k * j η ^ n := by
  induction n with
  | zero => exact ⟨1, U.K.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    refine ⟨_, U.K.mul_mem hg (ad_mem hη k hk), ?_⟩
    have hc : j η * i k = i (B.ad η k) * j η := by
      rw [← r.right, B.right_eq_left_ad, r.left]
    rw [pow_succ', he, r.left, pow_succ', map_mul, mul_assoc, ← mul_assoc (j η), hc]
    simp only [mul_assoc]

private theorem conjugate_pow (r : TwistedRealization B i j)
    (h : IsTwistedJordan p B j δ η u) (hm : j η ^ m = 1) (x : G) :
    j (B.conj x δ) ^ m = i ((x⁻¹ * u * x) ^ m) := by
  have he : j (B.conj x δ) = MulAut.conj (i x)⁻¹ (j δ) := by
    rw [TwistedSpace.conj, r.right, r.left, map_inv, MulAut.conj_apply, inv_inv]
  rw [he, ← map_pow, finite_pow r h hm, MulAut.conj_apply, inv_inv,
    show x⁻¹ * u * x = MulAut.conj x⁻¹ u by rw [MulAut.conj_apply, inv_inv],
    ← map_pow, MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv]

omit [TopologicalSpace H] in
private theorem conj_coordinate (h : IsTwistedJordan p B j δ η u) (x : G) :
    B.conj x δ = B.left (x⁻¹ * u * x * (x⁻¹ * B.ad η x)) η := by
  rw [h.factor, TwistedSpace.conj, B.commute, B.commute, B.right_eq_left_ad]
  simp only [← B.mul_left, mul_assoc, mul_inv_cancel_left]

private theorem unipotent_conj [IsTopologicalGroup G] (hu : IsTopUnipotent p u) (x : G) :
    IsTopUnipotent p (x⁻¹ * u * x) := by
  have hc := (hu.const_mul x⁻¹).mul_const x
  have hp (n : ℕ) : (x⁻¹ * u * x) ^ n = x⁻¹ * u ^ n * x := by
    rw [show x⁻¹ * u * x = MulAut.conj x⁻¹ u by rw [MulAut.conj_apply, inv_inv],
      ← map_pow, MulAut.conj_apply, inv_inv]
  unfold IsTopUnipotent
  simp only [hp]
  simpa using hc

private theorem extract (r : TwistedRealization B i j) (h : IsTwistedJordan p B j δ η u)
    (hδ : U.test B δ ≠ 0) (hp : HasPrimeToPowerIn p (j δ) (U.K.map i)) :
    u ∈ U.K ∧ U.test B η ≠ 0 := by
  obtain ⟨a, -, hpa, k, hk, he⟩ := hp
  obtain ⟨b, -, hpb, hb⟩ := h.finite
  have hm : j η ^ (a * b) = 1 := by rw [Nat.mul_comm, pow_mul, hb, one_pow]
  have he' : k ^ b = u ^ (a * b) := r.embedding.injective (by
    rw [map_pow, he, ← pow_mul, finite_pow r h hm])
  have hu := mem_of_pow U h.unipotent (hpa.mul_right hpb) (he' ▸ U.K.pow_mem hk b)
  refine ⟨hu, ?_⟩
  have ht := (test_left_iff hδ u⁻¹).mpr (U.K.inv_mem hu)
  rwa [h.factor, ← B.mul_left, inv_mul_cancel, B.one_left] at ht

/-- Support of the twisted unit and its restriction to the centralizer of the finite part. -/
theorem jordanSupport : JordanSupportStatement.{u, v, w} := by
  intro p _ G X H _ _ _ _ _ B U i j r δ η u h
  refine ⟨fun hδ hp => extract r h hδ hp, ?_⟩
  intro hη x
  rw [conj_coordinate h x]
  constructor
  · rw [test_left_iff hη]
    refine ⟨fun hg => ?_, fun ⟨hy, hv⟩ => U.K.mul_mem hv hy⟩
    obtain ⟨m, -, hpm, hm⟩ := h.finite
    obtain ⟨k, hk, he⟩ := pow_in_coset r hη _ hg m
    rw [← conj_coordinate h x, conjugate_pow r h hm, hm, mul_one] at he
    have hv := mem_of_pow U (unipotent_conj h.unipotent x) hpm
      (show (x⁻¹ * u * x) ^ m ∈ U.K by rw [r.embedding.injective he]; exact hk)
    exact ⟨by simpa only [inv_mul_cancel_left] using U.K.mul_mem (U.K.inv_mem hv) hg, hv⟩
  · intro hx
    rw [(B.mem_centralizer_iff_ad_eq η x).mp hx, inv_mul_cancel, mul_one]
    by_cases hg : x⁻¹ * u * x ∈ U.K
    · rw [Set.indicator_of_mem hg]
      have ht := (test_left_iff hη _).mpr hg
      unfold TwistedUnit.test at ht ⊢
      exact Set.indicator_of_mem (Set.mem_of_indicator_ne_zero ht) _
    · rw [Set.indicator_of_notMem hg]
      exact not_ne_iff.mp (mt (test_left_iff hη _).mp hg)

end Langlands.Endoscopy.Weighted
