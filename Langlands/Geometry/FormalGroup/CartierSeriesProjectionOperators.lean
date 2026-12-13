import Langlands.Geometry.FormalGroup.CartierSeriesProjection
import Langlands.Geometry.FormalGroup.CartierSeriesSubstitution
import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Substitutions on the Cartier series projection -/

noncomputable section

namespace Langlands.DieudonneCovectors.CartierSeries

open WittCovector ArtinHasse Filter

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

private theorem coeff_mul_teich_inv [Invertible (p : R)] (x : WittVector p R) (r : R) :
    x * WittVector.teichmuller p r = WittVector.mk p (fun i => r^(p^i) * x.coeff i) := by
  apply (WittVector.ghostMap.bijective_of_invertible p R).1
  rw [map_mul]
  funext n
  rw [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostMap_apply,
    WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller,
    WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    aeval_wittPolynomial, aeval_wittPolynomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [WittVector.coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le h]
  ring

omit [CommRing R] in
private theorem coeff_mul_teich_int (x : WittVector p (MvPolynomial R ℤ))
    (r : MvPolynomial R ℤ) (i : ℕ) :
    (x * WittVector.teichmuller p r).coeff i = r^(p^i) * x.coeff i := by
  let f : MvPolynomial R ℤ →+* MvPolynomial R ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  apply (show Function.Injective f from MvPolynomial.map_injective _ Int.cast_injective)
  rw [← WittVector.map_coeff, map_mul, WittVector.map_teichmuller, coeff_mul_teich_inv,
    WittVector.coeff_mk, WittVector.map_coeff, map_mul, map_pow]

/-- Multiplication by a Teichmüller vector acts by a power at each coordinate. -/
theorem coeff_mul_teich (x : WittVector p R) (r : R) (i : ℕ) :
    (x * WittVector.teichmuller p r).coeff i = r^(p^i) * x.coeff i := by
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) id
  have hf : Function.Surjective f := fun t => ⟨MvPolynomial.X t, MvPolynomial.eval₂Hom_X' _ _ _⟩
  obtain ⟨y, rfl⟩ := WittVector.map_surjective f hf x
  obtain ⟨s, rfl⟩ := hf r
  rw [← WittVector.map_teichmuller, ← map_mul, WittVector.map_coeff, coeff_mul_teich_int,
    map_mul, map_pow, WittVector.map_coeff]

namespace Projectable

variable {x : C p R}

theorem dilate (hx : Projectable x) : Projectable (CartierSeries.dilate p R x) := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨I, δ, hI, hδ, he⟩ := hx.tail
  refine ⟨by rw [coeff_dilate, ite_eq_left (by linarith), zero_div, hx.one], I, δ, hI, hδ, ?_⟩
  intro q hq h
  rw [coeff_dilate]
  split
  · exact he _ (div_pos hq (by linarith)) (lt_of_le_of_lt (div_le_self hq.le hp.le) h)
  exact I.zero_mem

theorem scale (hx : Projectable x) (w : Weight p R) : Projectable (CartierSeries.scale w x) := by
  obtain ⟨I, δ, hI, hδ, he⟩ := hx.tail
  refine ⟨by rw [coeff_scale, w.zero, hx.one, one_mul], I, δ, hI, hδ, ?_⟩
  intro q hq h
  rw [coeff_scale]
  exact I.mul_mem_left _ (he _ hq h)

variable [CharP R p]

theorem project_dilate (hx : Projectable x) (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] [Algebra k R] : hx.dilate.project = Full.verschiebung (k := k) hx.project := by
  ext i
  have ht : ∀ᶠ N in atTop, coord (reduce p R) (grid p (N+1) (coeff x)) (p^(N+1-(i+1))) =
      hx.project.coeff (i+1) := (tendsto_add_atTop_nat 1).eventually (hx.eventually_coord (i+1))
  obtain ⟨N, he, hf, hn⟩ := ((hx.dilate.eventually_coord i).and
    (ht.and (eventually_ge_atTop i))).exists
  rw [Full.verschiebung_coeff, ← he, ← hf, Nat.add_sub_add_right]
  apply coord_congr _ (pow_pos (Fact.out : p.Prime).pos _)
  intro l hl _
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have hq : j * mesh p N < p := by
    apply lt_of_le_of_lt _ (mesh_lt p i)
    rw [← mesh_shift hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hl j hj).2) (mesh_pos p N).le
  rw [grid_coeff, grid_coeff, coeff_dilate, ite_eq_left hq,
    mesh, mesh, pow_succ, mul_inv, div_eq_mul_inv, mul_assoc]

/-- Scaling by compatible roots multiplies the `-i` entry by the `i`th root. -/
theorem project_scale_coeff (hx : Projectable x) (r : ℕ → R) (hr : ∀ i, r (i+1)^p = r i) (i : ℕ) :
    (hx.scale (Weight.ofRoots p r hr)).project.coeff i = r i * hx.project.coeff i := by
  obtain ⟨N, he, hf, hn⟩ := (((hx.scale (Weight.ofRoots p r hr)).eventually_coord i).and
    ((hx.eventually_coord i).and (eventually_ge_atTop i))).exists
  have hp := (Fact.out : p.Prime)
  have heq (j : ℕ) : (Weight.ofRoots p r hr).val (j * mesh p N) = r N ^ j := by
    apply Weight.ofRoots_val r hr (mul_nonneg (Nat.cast_nonneg _) (mesh_pos _ _).le)
    rw [mesh, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)), mul_one]
  have hg : grid p N (coeff (CartierSeries.scale (Weight.ofRoots p r hr) x)) =
      PowerSeries.rescale (r N) (grid p N (coeff x)) := by
    ext j
    rw [grid_coeff, PowerSeries.coeff_rescale, grid_coeff, coeff_scale, heq]
  have hri := heq (p^(N-i))
  rw [mesh_shift hn, Weight.ofRoots_val r hr (mesh_pos _ _).le
    (m := 1) (n := i) (by rw [mesh, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)),
      Nat.cast_one]), pow_one] at hri
  rw [← he, ← hf, hg, coord_rescale _ _ _ (pow_pos hp.pos _), ← hri]

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]

private theorem inverse_teich (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) (n : ℕ) :
    inverseFrobeniusIter p k n (WittVector.teichmuller p (r 0)) =
      WittVector.teichmuller p (r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (WittVector.frobeniusEquiv p k).symm
      (inverseFrobeniusIter p k n (WittVector.teichmuller p (r 0))) = _
    rw [ih, RingEquiv.symm_apply_eq]
    change _ = WittVector.frobenius _
    ext j
    rw [WittVector.coeff_frobenius_charP]
    cases j with
    | zero => rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, hr]
    | succ j => rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega),
        WittVector.teichmuller_coeff_pos _ _ _ (by omega), zero_pow (Fact.out : p.Prime).ne_zero]

/-- The weight on `R` induced by a compatible sequence of roots in the base field. -/
def rootWeight (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] {k : Type*} [Field k]
    [Algebra k R] (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) : Weight p R :=
  Weight.ofRoots p (fun n => algebraMap k R (r n)) (fun i => by rw [← map_pow, hr])

/-- The compatible roots of a field element act by its Teichmüller lift. -/
theorem project_scale_roots (hx : Projectable x) (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i) :
    (hx.scale (rootWeight p R r hr)).project = WittVector.teichmuller p (r 0) • hx.project := by
  unfold rootWeight
  ext i
  obtain ⟨N, he, hn⟩ := ((Full.eventually_smulWindow (WittVector.teichmuller p (r 0))
    hx.project i).and (eventually_ge_atTop i)).exists
  change (window p N hx.project.coeff * WittVector.map (algebraMap k R)
    (inverseFrobeniusIter p k N (WittVector.teichmuller p (r 0)))).coeff (N-i) =
    (WittVector.teichmuller p (r 0) • hx.project).coeff i at he
  have hr' : ∀ j, r (i+j)^(p^j) = r i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hr, ih]
  have he' := hr' (N-i)
  rw [Nat.add_sub_of_le hn] at he'
  rw [project_scale_coeff, ← he, inverse_teich r hr, WittVector.map_teichmuller,
    coeff_mul_teich, ← map_pow, he', window_coeff, ite_eq_left (by omega), Nat.sub_sub_self hn]

end Projectable
end Langlands.DieudonneCovectors.CartierSeries
