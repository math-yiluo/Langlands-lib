import Langlands.Endoscopy.Weighted.TwistedJordan

/-! # Topological Jordan decomposition for a twisted realization -/

namespace Langlands.Endoscopy.Weighted

open Filter Topology KazhdanPatterson

universe u v w

variable {G : Type u} {X : Type v} {H : Type w} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] {p : ℕ}

section Ambient

variable [IsTopologicalGroup H] {x s y : H}

omit [IsTopologicalGroup H] in
private theorem cluster_of_powers (hx : IsCompactElement x) (f : ℕ → ℕ) :
    ∃ s, MapClusterPt s atTop (fun n => x ^ f n) := by
  have hmem : ∀ᶠ n in atTop, x ^ f n ∈ closure (Subgroup.zpowers x : Set H) :=
    Eventually.of_forall fun n => subset_closure ((Subgroup.zpowers x).pow_mem
      (Subgroup.mem_zpowers x) (f n))
  obtain ⟨s, -, hs⟩ := IsCompact.exists_mapClusterPt (u := fun n => x ^ f n) hx
    (le_principal_iff.mpr (mem_map.mpr hmem))
  exact ⟨s, hs⟩

/-- Two powers in the same right coset give a positive power in `U`. -/
private theorem pow_mem_open (hx : IsCompactElement x) (U : OpenSubgroup H) :
    ∃ n : ℕ, 0 < n ∧ x ^ n ∈ U := by
  obtain ⟨a, ha⟩ := cluster_of_powers hx id
  have hnear : ∀ᶠ z in 𝓝 a, z * a⁻¹ ∈ U :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (U.isOpen.mem_nhds (show a * a⁻¹ ∈ U by simp))
  have hfreq : ∃ᶠ n : ℕ in atTop, x ^ n * a⁻¹ ∈ U := ha.frequently hnear
  obtain ⟨b, hb⟩ := hfreq.exists
  obtain ⟨c, hc, hbc⟩ := (hfreq.and_eventually (eventually_gt_atTop b)).exists
  refine ⟨c - b, Nat.sub_pos_of_lt hbc, ?_⟩
  rw [pow_sub x hbc.le]
  change x ^ c * (x ^ b)⁻¹ ∈ U.toSubgroup
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
    U.mul_mem hc (U.inv_mem hb)

/-- Each power in the sequence lies in the coset `x J` by Euler’s congruence.
Closedness places the cluster point in the same coset. -/
private theorem residual_mem (hp : 0 < p) {m : ℕ} (hpm : p.Coprime m)
    (hs : MapClusterPt s atTop (fun j : ℕ => x ^ (p ^ (m.totient * j))))
    (J : Subgroup H) (hJ : IsClosed (J : Set H)) (hx : x ^ m ∈ J) : s⁻¹ * x ∈ J := by
  have hc : IsClosed {z : H | z⁻¹ * x ∈ J} :=
    hJ.preimage (continuous_id.inv.mul continuous_const)
  apply hc.mem_of_mapClusterPt hs
  refine Eventually.of_forall fun j => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p ^ (m.totient * j) = 1 + m * k :=
    (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hp)).mp
      (by simpa only [one_pow, pow_mul] using ((Nat.ModEq.pow_totient hpm).pow j).symm)
  change (x ^ (p ^ (m.totient * j)))⁻¹ * x ∈ J
  rw [hk, pow_add, pow_one, pow_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact J.inv_mem (J.pow_mem hx k)

omit [IsTopologicalGroup H] in
/-- Topological unipotence is unchanged by removing an initial block of iterates. -/
private theorem unipotent_of_pow {k : ℕ} (h : IsTopUnipotent p (x ^ (p ^ k))) :
    IsTopUnipotent p x := by
  apply (tendsto_add_atTop_iff_nat (f := fun j : ℕ => x ^ (p ^ j)) k).mp
  simpa only [IsTopUnipotent, Nat.add_comm _ k, pow_add, pow_mul] using h

/-- A single open subgroup suffices. Apply closedness to the `p ^ k`-th power of the
complementary part, where `p ^ k` is the primary part of an exponent reaching `U`. -/
private theorem ambient_exists [T2Space H] (hp : p.Prime) (U : OpenSubgroup H)
    (hU : ∀ z ∈ U, IsTopUnipotent p z) (hx : IsCompactElement x) :
    ∃ s y, IsTopologicalJordanDecomposition p x s y := by
  obtain ⟨n, hn, hxn⟩ := pow_mem_open hx U
  obtain ⟨k, m, hnd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn.ne' (by simp [he, h]))
  have hpm := hp.coprime_iff_not_dvd.mpr hnd
  have hxk : (x ^ (p ^ k)) ^ m ∈ U := by rwa [← pow_mul, ← he]
  have hxm : IsTopUnipotent p (x ^ m) := by
    apply unipotent_of_pow (k := k)
    rw [pow_right_comm]
    exact hU _ hxk
  obtain ⟨s, hs⟩ := cluster_of_powers hx (fun j => p ^ (m.totient * j))
  have hcomm : Commute s x := by
    have hc : IsClosed {z : H | z * x = x * z} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact hc.mem_of_mapClusterPt hs (Eventually.of_forall fun _ => (Commute.refl x).pow_left _)
  have hsOrder : s ^ m = 1 := by
    have hstep : Tendsto (fun j : ℕ => m.totient * j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (Nat.totient_pos.mpr hm)) tendsto_id
    have ht : Tendsto (fun j : ℕ => (x ^ (p ^ (m.totient * j))) ^ m) atTop (𝓝 1) := by
      unfold IsTopUnipotent at hxm
      simpa only [Function.comp_def, pow_right_comm x m] using hxm.comp hstep
    have hsm := hs.continuousAt_comp (continuous_id.pow m).continuousAt
    exact eq_of_nhds_neBot (hsm.clusterPt.mono ht).neBot
  refine ⟨s, s⁻¹ * x, (mul_inv_cancel_left s x).symm,
    (Commute.refl s).inv_right.mul_right hcomm, ⟨m, hm, hpm, hsOrder⟩, ?_⟩
  apply unipotent_of_pow (k := k)
  apply hU
  rw [hcomm.inv_left.mul_pow, inv_pow]
  apply residual_mem hp.pos hpm _ U.toSubgroup U.isClosed hxk
  simpa only [Function.comp_def, Pi.pow_apply, id_eq, pow_right_comm x (p ^ k)] using
    hs.continuousAt_comp (continuous_id.pow (p ^ k)).continuousAt

/-- A common exponent lets the sequence converging to `s` also recover `y` inside `J`. -/
private theorem ambient_mem_iff (hp : 0 < p) (h : IsTopologicalJordanDecomposition p x s y)
    (J : Subgroup H) (hJ : IsClosed (J : Set H)) :
    y ∈ J ↔ HasPrimeToPowerIn p x J := by
  obtain ⟨m, hm, hpm, hsm⟩ := h.2.2.1
  constructor
  · intro hy
    refine ⟨m, hm, hpm, ?_⟩
    rw [h.1, h.2.1.mul_pow, hsm, one_mul]
    exact J.pow_mem hy m
  · rintro ⟨n, hn, hpn, hxn⟩
    have hs : s ^ (m * n) = 1 := by rw [pow_mul, hsm, one_pow]
    have hx : x ^ (m * n) ∈ J := by
      rw [Nat.mul_comm, pow_mul]
      exact J.pow_mem hxn m
    have ht := h.tendsto_part hp (Nat.mul_pos hm hn) (hpm.mul_right hpn) hs
    have hr := residual_mem hp (hpm.mul_right hpn) ht.mapClusterPt J hJ hx
    rwa [h.1, inv_mul_cancel_left] at hr

private theorem ambient_conj (h : IsTopologicalJordanDecomposition p x s y) (a : H) :
    IsTopologicalJordanDecomposition p (a⁻¹ * x * a) (a⁻¹ * s * a) (a⁻¹ * y * a) := by
  let c := (MulAut.conj a).symm
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  change IsTopologicalJordanDecomposition p (c x) (c s) (c y)
  obtain ⟨hxy, hsy, ⟨m, hm, hpm, hs⟩, hy⟩ := h
  refine ⟨by rw [hxy, map_mul], hsy.map c, ⟨m, hm, hpm, ?_⟩, ?_⟩
  · rw [← map_pow, hs, map_one]
  · simpa only [Function.comp_def, map_pow, map_one] using (hc.tendsto 1).comp hy

end Ambient

section Realization

variable {B : TwistedSpace G X} {i : G →* H} {j : X → H} {δ η : X} {u : G}

private theorem TwistedRealization.injective (r : TwistedRealization B i j) :
    Function.Injective j := by
  intro a b hab
  obtain ⟨g, hg⟩ := (B.left_bijective b).2 a
  change B.left g b = a at hg
  have hi : i g * j b = i 1 * j b := by rw [← r.left, hg, hab, map_one, one_mul]
  have hg1 := r.embedding.injective (mul_right_cancel hi)
  rw [← hg, hg1, B.one_left]

/-- The ambient decomposition both detects the two bitorsor equalities and tests
convergence in the embedded group. -/
private theorem TwistedRealization.jordan_iff (r : TwistedRealization B i j) :
    IsTwistedJordan p B j δ η u ↔ IsTopologicalJordanDecomposition p (j δ) (j η) (i u) := by
  have hu : IsTopUnipotent p u ↔ IsTopUnipotent p (i u) := by
    unfold IsTopUnipotent
    rw [r.embedding.tendsto_nhds_iff]
    simp only [Function.comp_def, map_one, map_pow]
  constructor
  · intro h
    refine ⟨?_, ?_, h.finite, hu.mp h.unipotent⟩
    · rw [h.factor, ← h.commute, r.right]
    · change j η * i u = i u * j η
      rw [← r.right, ← r.left, h.commute]
  · intro h
    refine ⟨r.injective ?_, r.injective ?_, h.2.2.1, hu.mpr h.2.2.2⟩
    · rw [r.left, h.1, h.2.1.eq]
    · rw [r.right, r.left, h.2.1.eq]

end Realization

/-- Topological Jordan decomposition of compact twisted points, uniqueness, equivariance,
the full centralizer and the prime-to-`p` power test for closed subgroups. -/
theorem twistedJordan : TwistedJordanStatement.{u, v, w} := by
  intro p hp G X H _ _ _ _ _ _ _ B i j r
  constructor
  · rintro ⟨U, hU⟩ δ hx hpower
    obtain ⟨s, y, h⟩ := ambient_exists hp U hU hx
    have hy : y ∈ i.range :=
      (ambient_mem_iff hp.pos h i.range r.embedding.isClosed_range).mpr hpower
    obtain ⟨u, rfl⟩ := hy
    refine ⟨B.left u⁻¹ δ, u, r.jordan_iff.mpr ?_⟩
    have hs : j (B.left u⁻¹ δ) = s := by
      rw [r.left, map_inv, h.1, h.2.1.eq, inv_mul_cancel_left]
    rwa [hs]
  intro δ η u h
  have hd := r.jordan_iff.mp h
  have uniq : ∀ η' u', IsTwistedJordan p B j δ η' u' → η = η' ∧ u = u' := by
    intro η' u' h'
    obtain ⟨he, hu⟩ := hd.unique hp.pos (r.jordan_iff.mp h')
    exact ⟨r.injective he, r.embedding.injective hu⟩
  have conj : ∀ g, IsTwistedJordan p B j (B.conj g δ) (B.conj g η) (g⁻¹ * u * g) := by
    intro g
    apply r.jordan_iff.mpr
    simp only [TwistedSpace.conj, r.right, r.left, map_mul, map_inv]
    exact ambient_conj hd (i g)
  refine ⟨uniq, conj, ?_, ?_⟩
  · intro g
    change B.conj g δ = δ ↔ B.conj g η = η ∧ Commute g u
    have hc : g⁻¹ * u * g = u ↔ Commute g u := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      exact eq_comm
    have hg := conj g
    constructor
    · intro hδ
      rw [hδ] at hg
      obtain ⟨he, hu⟩ := uniq _ _ hg
      exact ⟨he.symm, hc.mp hu.symm⟩
    · rintro ⟨he, hu⟩
      rw [hg.factor, he, hc.mpr hu, ← h.factor]
  · intro K hK
    have hclosed : IsClosed (K.map i : Set H) := r.embedding.isClosedMap _ hK
    exact (Subgroup.mem_map_iff_mem r.embedding.injective).symm.trans
      (ambient_mem_iff hp.pos hd (K.map i) hclosed)

end Langlands.Endoscopy.Weighted
