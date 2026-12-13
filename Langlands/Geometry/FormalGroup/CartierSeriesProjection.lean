import Langlands.Geometry.FormalGroup.CartierSeriesGrid
import Langlands.Algebra.FullWittCovectorOperators
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace Langlands.DieudonneCovectors.CartierSeries

open ArtinHasse WittCovector Filter

universe u v

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [CharP R p]
  {x y : C p R}

/-- Canonical coefficient map in characteristic `p`. -/
def reduce (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] : ℤ_[p] →+* R :=
  (ZMod.castHom (dvd_refl p) R).comp PadicInt.toZMod

theorem eventually_mesh_lt (p : ℕ) [Fact p.Prime] {δ : ℚ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, mesh p i < δ := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hp.le)) (inv_lt_one_of_one_lt₀ hp)
  simpa only [mesh, inv_pow] using h.eventually (gt_mem_nhds hδ)

/-- The selected coordinates in covector order, padded by zeros. -/
def sampled (x : C p R) (N i : ℕ) : R :=
  if i ≤ N then coord (reduce p R) (grid p N (coeff x)) (p^(N-i)) else 0

private theorem sampled_mem {I : Ideal R} {δ : ℚ}
    (he : ∀ q, 0 < q → q < δ → coeff x q ∈ I) {i : ℕ} (hi : mesh p i < δ) (N : ℕ) :
    sampled x N i ∈ I := by
  unfold sampled
  split
  next h =>
    apply coord_mem _ (pow_pos (Fact.out : p.Prime).pos _)
    intro j hj hj'
    rw [grid_coeff]
    apply he _ (mul_pos (by exact_mod_cast hj) (mesh_pos p N))
    apply lt_of_le_of_lt _ hi
    rw [← mesh_shift h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj') (mesh_pos p N).le
  exact I.zero_mem

namespace Projectable

private theorem sampled_stable (hx : Projectable x) (i : ℕ) :
    ∃ r, ∀ᶠ N in atTop, sampled x N i = r := by
  obtain ⟨I, δ, hI, hδ, he⟩ := hx.tail
  obtain ⟨r, hr⟩ := grid_stable (reduce p R) (support_pwo x) hδ hI
    (F := coeff x) (fun _ h => h) he i
  refine ⟨r, ?_⟩
  filter_upwards [hr, eventually_ge_atTop i] with N h hi
  rw [sampled, ite_eq_left hi, h]

private theorem sampled_bound (hx : Projectable x) :
    ∃ B : TailBound R, ∀ N, B.Contains (sampled x N) := by
  obtain ⟨I, δ, ⟨m, hm⟩, hδ, he⟩ := hx.tail
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_mesh_lt p hδ)
  exact ⟨⟨I, M, m, by rw [pow_succ, hm, zero_mul]; rfl⟩,
    fun N i hi => sampled_mem he (hM i hi) N⟩

/-- Project to the full Witt covector with entries obtained by stabilization
at the rational exponents `1/p^i`. -/
def project (hx : Projectable x) : Full p R := by
  refine ⟨fun i => (hx.sampled_stable i).choose, ?_⟩
  obtain ⟨B, hB⟩ := hx.sampled_bound
  refine ⟨B, fun i hi => ?_⟩
  obtain ⟨N, hN⟩ := (hx.sampled_stable i).choose_spec.exists
  change (hx.sampled_stable i).choose ∈ B.ideal
  rw [← hN]
  exact hB N i hi

theorem eventually_sampled (hx : Projectable x) (i : ℕ) :
    ∀ᶠ N in atTop, sampled x N i = hx.project.coeff i :=
  (hx.sampled_stable i).choose_spec

theorem eventually_coord (hx : Projectable x) (i : ℕ) :
    ∀ᶠ N in atTop, coord (reduce p R) (grid p N (coeff x)) (p^(N-i)) = hx.project.coeff i := by
  filter_upwards [hx.eventually_sampled i, eventually_ge_atTop i] with N h hi
  rwa [sampled, ite_eq_left hi] at h

private theorem eventually_window (hx : Projectable x) (M : ℕ) :
    ∀ᶠ N in atTop, window p M (sampled x N) = window p M hx.project.coeff := by
  have h : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (M+1), sampled x N i = hx.project.coeff i :=
    (eventually_all_finset _).mpr fun i _ => hx.eventually_sampled i
  filter_upwards [h] with N hN
  ext j
  rw [window_coeff, window_coeff, hN _ (Finset.mem_range.mpr (by omega))]

private theorem eventually_add (hx : Projectable x) (hy : Projectable y) (i : ℕ) :
    ∀ᶠ N in atTop, addWindow p (sampled x N) (sampled y N) N i =
      (hx.project + hy.project).coeff i := by
  obtain ⟨B, hB⟩ := hx.sampled_bound
  obtain ⟨D, hD⟩ := hy.sampled_bound
  let E := B.merge D
  obtain ⟨M, hM, hle⟩ := ((Full.eventually_addWindow hx.project hy.project i).and
    (eventually_ge_atTop (max E.start i + E.exponent))).exists
  filter_upwards [hx.eventually_window M, hy.eventually_window M, eventually_ge_atTop M]
    with N he hf hn
  have hb : E.Contains (sampled x N) := B.merge_contains_left (hB N)
  have hd : E.Contains (sampled y N) := B.merge_contains_right (hD N)
  rw [addWindow_stable E.nilpotent (hle.trans hn) hb hd,
    ← addWindow_stable E.nilpotent hle hb hd, addWindow, he, hf]
  exact hM

private theorem trunc_sampled (x : C p R) (N : ℕ) :
    WittVector.truncate (N+1) (window p N (sampled x N)) =
      WittVector.truncate (N+1) (projection (reduce p R) (grid p N (coeff x))) := by
  apply TruncatedWittVector.ext
  intro j
  change (window p N (sampled x N)).coeff j.val =
    coord (reduce p R) (grid p N (coeff x)) (p^j.val)
  have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  rw [window_coeff, ite_eq_left hj, sampled, ite_eq_left (by omega), Nat.sub_sub_self hj]

omit [Fact p.Prime] [CharP R p] in
private theorem grid_constant (hx : Projectable x) (N : ℕ) :
    PowerSeries.constantCoeff (grid p N (coeff x)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, grid_coeff, Nat.cast_zero, zero_mul, hx.one]

/-- The projection sends multiplication to full covector addition. -/
theorem project_mul (hx : Projectable x) (hy : Projectable y) :
    (hx.mul hy).project = hx.project + hy.project := by
  ext i
  obtain ⟨N, hN, he, hf⟩ := ((hx.eventually_add hy i).and
    ((hx.eventually_coord_mul hy (reduce p R) i).and ((hx.mul hy).eventually_coord i))).exists
  have ht := congrArg (TruncatedWittVector.coeff (⟨N-i, by omega⟩ : Fin (N+1)))
    (show WittVector.truncate (N+1) (window p N (sampled x N) + window p N (sampled y N)) =
      WittVector.truncate (N+1) (projection (reduce p R)
        (grid p N (coeff x) * grid p N (coeff y))) by
      rw [map_add, trunc_sampled, trunc_sampled, ← map_add,
        projection_mul _ (hx.grid_constant N) (hy.grid_constant N)])
  exact (he.trans hf).symm.trans (ht.symm.trans hN)

omit [CharP R p] in
theorem unit (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Projectable (1 : C p R) := by
  refine ⟨by simp, ⊥, 1, ⟨1, by simp⟩, zero_lt_one, ?_⟩
  intro q h _
  simp [h.ne']

@[simp] theorem project_one (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] :
    (unit p R).project = 0 := by
  have he := (unit p R).project_mul (unit p R)
  simp only [one_mul] at he
  exact (add_left_cancel (show (unit p R).project + (unit p R).project =
    (unit p R).project + 0 by rw [← he, add_zero]))

omit [Fact p.Prime] [CharP R p] in
theorem map (hx : Projectable x) {S : Type*} [CommRing S] (f : R →+* S) :
    Projectable (CartierSeries.map p f x) := by
  obtain ⟨I, δ, ⟨m, hm⟩, hδ, he⟩ := hx.tail
  refine ⟨by rw [coeff_map, hx.one, map_one], I.map f, δ, ⟨m, ?_⟩, hδ, ?_⟩
  · rw [← Ideal.map_pow, hm, Ideal.zero_eq_bot, Ideal.map_bot]; rfl
  intro q hq h
  rw [coeff_map]
  exact Ideal.mem_map_of_mem f (he q hq h)

theorem project_map_coeff (hx : Projectable x) {S : Type*} [CommRing S] [CharP S p]
    (f : R →+* S) (i : ℕ) : (hx.map f).project.coeff i = f (hx.project.coeff i) := by
  obtain ⟨N, hN, he⟩ := (((hx.map f).eventually_coord i).and (hx.eventually_coord i)).exists
  have hr : f.comp (reduce p R) = reduce p S := by
    rw [reduce, reduce, ← RingHom.comp_assoc, RingHom.ext_zmod
      (f.comp (ZMod.castHom (dvd_refl p) R)) (ZMod.castHom (dvd_refl p) S)]
  have hg : PowerSeries.map f (grid p N (coeff x)) = grid p N (coeff (CartierSeries.map p f x)) := by
    ext n
    rw [PowerSeries.coeff_map, grid_coeff, grid_coeff, coeff_map]
  rw [← he, ← hN, map_coord, hr, hg]

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]

theorem project_map (hx : Projectable x) {S : Type v} [CommRing S] [CharP S p] [Algebra k S]
    (f : R →ₐ[k] S) : (hx.map f.toRingHom).project = Full.map f hx.project := by
  ext i
  exact hx.project_map_coeff f.toRingHom i

theorem project_frobenius (hx : Projectable x) (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] [Algebra k R] :
    (hx.map (_root_.frobenius R p)).project = Full.frobenius (k := k) hx.project := by
  ext i
  exact hx.project_map_coeff (_root_.frobenius R p) i

end Projectable
end Langlands.DieudonneCovectors.CartierSeries
