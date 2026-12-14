import Langlands.Covering.KazhdanPatterson.KPPolynomialPowerRoot

/-! # Centralizers of invertible endomorphisms with semisimple power -/

noncomputable section
namespace Langlands.KazhdanPatterson

open _root_.Algebra Module Finset

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] {n r : ℕ} {c : ℤ}

/-- The cyclic Fourier projector for the eigenvalue `ζ ^ (-i)` of `t`. -/
def kpCyclicProjector (ζ : F) (t : A) (i : Fin n) : A :=
  (n : F)⁻¹ • ∑ k ∈ range n, (ζ ^ i.val • t) ^ k

variable {ζ : F} {t : A}

private theorem comm_proj {b : A} (h : Commute b t) (i : Fin n) :
    Commute b (kpCyclicProjector ζ t i) := by
  unfold kpCyclicProjector
  exact (Commute.sum_right _ _ _ (fun k _ => (h.smul_right _).pow_right k)).smul_right _

private theorem sum_proj (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (t : A) :
    ∑ i : Fin n, kpCyclicProjector ζ t i = 1 := by
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  unfold kpCyclicProjector
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (mem_range.mpr hn')]
  · simp [← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hn]
  intro k hk hk0
  have hsum : ∑ i : Fin n, (ζ ^ k) ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (mul_eq_zero.mp (show (ζ ^ k - 1) * (∑ i ∈ range n, (ζ ^ k) ^ i) = 0 by
      rw [mul_geom_sum, ← pow_mul, mul_comm k, pow_mul, hζ.pow_eq_one, one_pow, sub_self])).resolve_left
    exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hk0 (mem_range.mp hk))
  simp_rw [smul_pow, ← pow_mul, mul_comm _ k, pow_mul]
  rw [← Finset.sum_smul, hsum, zero_smul]

private theorem proj_eigen (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (ht : t ^ n = 1)
    (i : Fin n) : t * kpCyclicProjector ζ t i = (ζ ^ i.val)⁻¹ • kpCyclicProjector ζ t i := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have hz : ζ ^ i.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn')
  rw [eq_inv_smul_iff₀ hz, ← smul_mul_assoc]
  let a := ζ ^ i.val • t
  have ha : a ^ n = 1 := by
    unfold a
    rw [smul_pow, ← pow_mul, mul_comm i.val, pow_mul, hζ.pow_eq_one,
      one_pow, ht, one_smul]
  have he := mul_geom_sum a n
  rw [ha, sub_self, sub_mul, one_mul, sub_eq_zero] at he
  unfold kpCyclicProjector
  rw [mul_smul_comm, he]

theorem kpCyclicProjector_spec (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (ht : t ^ n = 1) :
    let e := fun i : Fin n => kpCyclicProjector ζ t i
    ∑ i, e i = 1 ∧ (∀ i, IsIdempotentElem (e i)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      ∀ b : A, Commute b t ↔ ∀ i, Commute b (e i) := by
  intro e
  have hs : ∑ i, e i = 1 := sum_proj hζ hn t
  have he (i : Fin n) : t * e i = (ζ ^ i.val)⁻¹ • e i := proj_eigen hζ hn ht i
  have ho (i j : Fin n) (hij : i ≠ j) : e i * e j = 0 := by
    have hne : (ζ ^ i.val)⁻¹ - (ζ ^ j.val)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
      hij (Fin.ext (hζ.pow_inj i.isLt j.isLt (inv_injective h)))
    apply (smul_eq_zero.mp (show ((ζ ^ i.val)⁻¹ - (ζ ^ j.val)⁻¹) • (e i * e j) = 0 from ?_)).resolve_left hne
    rw [sub_smul, ← smul_mul_assoc, ← he, (comm_proj (ζ := ζ) (Commute.refl t) i).eq,
      mul_assoc, he, mul_smul_comm, sub_self]
  refine ⟨hs, ?_, ho, fun b => ⟨fun h i => comm_proj h i, fun hb => ?_⟩⟩
  · intro i
    have h := congrArg (e i * ·) hs
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => ho i j hj.symm)
      (fun hi => (hi (mem_univ i)).elim), mul_one] at h
    exact h
  · have h : t = ∑ i, (ζ ^ i.val)⁻¹ • e i := by
      simp_rw [← he, ← Finset.mul_sum, hs, mul_one]
    rw [h]
    exact Commute.sum_right _ _ _ fun i _ => (hb i).smul_right _

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- Inside the centralizer of the power, commuting with the root amounts to
preserving a decomposition by orthogonal idempotents. -/
theorem kpPowerCentralizer (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (x : (End F M)ˣ)
    (hs : ((x : End F M) ^ n).IsSemisimple) :
    ∃ e : Fin n → End F M, ∑ i, e i = 1 ∧ (∀ i, IsIdempotentElem (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ (∀ i, Commute (x : End F M) (e i)) ∧
      ∀ b : End F M, Commute b (x : End F M) ↔
        Commute b ((x : End F M) ^ n) ∧ ∀ i, Commute b (e i) := by
  obtain ⟨u, hu, he⟩ := kpPolynomialRoots_nonempty h hr (x : End F M) hs
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have hunit : IsUnit u := (isUnit_pow_iff hn').mp (he.symm ▸ x.isUnit.pow n)
  obtain ⟨z, rfl⟩ := hunit
  let t := (x : End F M) * (↑z⁻¹ : End F M)
  have hx : Commute (x : End F M) ↑z :=
    commute_of_mem_adjoin_singleton_of_commute hu ((Commute.refl _).pow_right _)
  have ht : t ^ n = 1 := by
    unfold t
    rw [hx.units_inv_right.mul_pow, ← he, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.mul_inv]
  obtain ⟨hsum, hi, ho, hc⟩ := kpCyclicProjector_spec hζ hn ht
  refine ⟨_, hsum, hi, ho, (hc _).mp ((Commute.refl _).mul_right hx.units_inv_right), fun b => ?_⟩
  rw [← hc]
  constructor
  · intro hb
    have hz : Commute b ↑z := commute_of_mem_adjoin_singleton_of_commute hu (hb.pow_right _)
    exact ⟨hb.pow_right _, hb.mul_right hz.units_inv_right⟩
  · rintro ⟨hb, hb'⟩
    have hz : Commute b ↑z := commute_of_mem_adjoin_singleton_of_commute hu hb
    simpa [t, mul_assoc] using hb'.mul_right hz

end Langlands.KazhdanPatterson
