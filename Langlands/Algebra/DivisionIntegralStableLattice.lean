import Langlands.Algebra.DivisionTraceDual
import Langlands.Algebra.DivisionLatticeChains

/-! # Stable lattices of integral matrices

Let `D` be a central division algebra over a nonarchimedean local field `K` and `Y ∈ M_m(D)`
with `m > 0`. If `Y` is a root of a monic polynomial with coefficients in `𝒪_K`, then `Y`
stabilizes a lattice of `D^m`: the lattice `∑_{k < N} Y^k Λ_0` spanned by the images of the
standard lattice `Λ_0 = 𝒪_D^m` under the powers `Y^k`, `k` below the degree `N` of the polynomial.
-/

noncomputable section

open Matrix ValuativeRel

namespace Langlands.CentralDivision

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K D]
  [Algebra.IsCentral K D] in
/-- A scalar of `K` acts on column vectors as right multiplication by its image in `D`. -/
theorem smul_eq_rmulHom (a : K) (v : Fin m → D) : a • v = rmulHom m (algebraMap K D a) v := by
  funext i
  rw [rmulHom_apply, Pi.smul_apply, Algebra.smul_def, Algebra.commutes]

/-- **Integral matrices stabilize a lattice.** If `m > 0` and `Y ∈ M_m(D)` is a root of a monic
polynomial with coefficients in `𝒪_K`, then some lattice `L` of `D^m` satisfies `Y L ⊆ L`. -/
theorem exists_isLattice_latMap_le (hm : 0 < m) (Y : Matrix (Fin m) (Fin m) D)
    {p : Polynomial K} (hp : p.Monic) (hint : ∀ i, valuation K (p.coeff i) ≤ 1)
    (hY : Polynomial.aeval Y p = 0) :
    ∃ L, IsLattice K D m L ∧ latMap m Y L ≤ L := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set N := p.natDegree with hNdef
  set L : AddSubgroup (Fin m → D) :=
    (Finset.range N).sup fun k => latMap m (Y ^ k) (stdLattice K D m 0) with hLdef
  have hN : 0 < N := by
    by_contra h
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp (by omega)
    rw [hp1, map_one] at hY
    exact one_ne_zero hY
  have hmemL : ∀ k < N, latMap m (Y ^ k) (stdLattice K D m 0) ≤ L := fun k hk =>
    Finset.le_sup (f := fun k => latMap m (Y ^ k) (stdLattice K D m 0)) (Finset.mem_range.mpr hk)
  have hRI : IsRightIntegral K D m L := by
    refine Finset.sup_induction ?_ (fun a ha b hb => isRightIntegral_sup ha hb)
      (fun k _ => isRightIntegral_latMap _ (isRightIntegral_stdLattice 0))
    intro c _ v hv
    rw [AddSubgroup.mem_bot] at hv ⊢
    rw [hv, map_zero]
  choose cf hcf using fun k : ℕ => exists_entries_mem_lattice (K := K) (Y ^ k)
  set c := (Finset.range N).sup cf
  have hLle : L ≤ stdLattice K D m (m * -(c : ℤ)) := by
    refine Finset.sup_le fun k hk => ?_
    have hck : cf k ≤ c := Finset.le_sup (f := cf) hk
    have h1 := latMap_stdLattice_mul_le (fun a b => hcf k a b) 0
    rw [mul_zero] at h1
    exact h1.trans (stdLattice_antitone (by
      have : (cf k : ℤ) ≤ c := by exact_mod_cast hck
      nlinarith))
  have hΛL : stdLattice K D m 0 ≤ L := by simpa [latMap_one] using hmemL 0 hN
  refine ⟨L, ⟨hRI, c, (stdLattice_antitone (by positivity)).trans hΛL, hLle⟩, ?_⟩
  -- the top power `Y ^ N` is a combination of the lower powers with integral coefficients
  have hYN : Y ^ N = -∑ i ∈ Finset.range N, p.coeff i • Y ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hNdef,
      Polynomial.coeff_natDegree, hp.leadingCoeff, one_smul] at hY
    exact eq_neg_of_add_eq_zero_right hY
  have htop : latMap m (Y ^ N) (stdLattice K D m 0) ≤ L := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_latMap.mp hu
    rw [hYN, neg_mulVec, Matrix.sum_mulVec, ← Finset.sum_neg_distrib]
    refine L.sum_mem fun i hi => ?_
    rw [smul_mulVec, ← mulVec_smul, ← mulVec_neg, ← neg_smul, smul_eq_rmulHom]
    refine hmemL i (Finset.mem_range.mp hi) (mem_latMap.mpr ⟨_, ?_, rfl⟩)
    refine isRightIntegral_stdLattice 0 _ ?_ v hv
    rw [algebraMap_mem_lattice_zero_iff, Valuation.map_neg]
    exact hint i
  -- stability, term by term
  rw [show latMap m Y L ≤ L ↔ L ≤ L.comap (mulVecHom m Y) from AddSubgroup.map_le_iff_le_comap]
  refine Finset.sup_le fun k hk => ?_
  rw [← AddSubgroup.map_le_iff_le_comap]
  change latMap m Y (latMap m (Y ^ k) (stdLattice K D m 0)) ≤ L
  rw [← latMap_mul, ← pow_succ']
  rcases Nat.lt_or_ge (k + 1) N with hk1 | hk1
  · exact hmemL (k + 1) hk1
  · rw [show k + 1 = N by have := Finset.mem_range.mp hk; omega]
    exact htop

end Langlands.CentralDivision
