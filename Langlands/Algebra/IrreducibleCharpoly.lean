import Langlands.MathlibBase
import Langlands.Group.GL.Blocks

noncomputable section

set_option autoImplicit false

namespace Langlands.IrreducibleCharpoly

open Polynomial Matrix

variable {k : Type*} [Field k] {n : ℕ}

/-- Polynomials intertwine along an intertwiner. -/
theorem aeval_mul_eq_mul_aeval (M G D : Matrix (Fin n) (Fin n) k) (h : M * G = G * D)
    (p : k[X]) : aeval M p * G = G * aeval D p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial j a =>
    have hs : SemiconjBy G D M := h.symm
    have hj : G * D ^ j = M ^ j * G := (hs.pow_right j)
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.mul_smul, hj]

/-- If the characteristic polynomial is irreducible, a nonzero polynomial of degree below the
size kills no nonzero vector. -/
theorem eq_zero_of_aeval_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) k)
    (hM : Irreducible M.charpoly) {p : k[X]} (hp : p ≠ 0) (hdeg : p.degree < n)
    {v : Fin n → k} (hv : aeval M p *ᵥ v = 0) : v = 0 := by
  have hndvd : ¬ M.charpoly ∣ p := by
    intro hd
    have := Polynomial.degree_le_of_dvd hd hp
    rw [Polynomial.degree_eq_natDegree M.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    exact absurd (lt_of_le_of_lt this hdeg) (lt_irrefl _)
  obtain ⟨a, b, hab⟩ := (hM.coprime_iff_not_dvd).mpr hndvd
  have h1 : aeval M b * aeval M p = 1 := by
    have := congrArg (aeval M) hab
    simpa [Matrix.aeval_self_charpoly] using this
  calc v = (aeval M b * aeval M p) *ᵥ v := by rw [h1, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- A nonzero intertwiner from the `D`-action into the space acted on by a matrix `M` with
irreducible characteristic polynomial is invertible: if `M * G = G * D`, `M.charpoly` is
irreducible and `G ≠ 0`, then `G.det ≠ 0`. -/
theorem det_ne_zero_of_mul_eq_mul (M G D : Matrix (Fin n) (Fin n) k)
    (hM : Irreducible M.charpoly) (h : M * G = G * D) (hG : G ≠ 0) : G.det ≠ 0 := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n → k, G *ᵥ x0 ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hG
    ext i j
    have := congrFun (hcon (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  set v := G *ᵥ x0
  let L : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun c => aeval M ((degreeLTEquiv k n).symm c : k[X]) *ᵥ v
      map_add' := fun c d => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun r c => by
        simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]
        rw [Matrix.smul_mulVec] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hc
    by_contra hc0
    set p : k[X] := ((degreeLTEquiv k n).symm c : k[X])
    have hp0 : p ≠ 0 := by
      intro hp
      apply hc0
      have : (degreeLTEquiv k n).symm c = 0 := Subtype.ext hp
      simpa using congrArg (degreeLTEquiv k n) this
    have hpdeg : p.degree < n := Polynomial.mem_degreeLT.mp ((degreeLTEquiv k n).symm c).2
    exact hx0 (eq_zero_of_aeval_mulVec_eq_zero M hM hp0 hpdeg hc)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  have hGs : Function.Surjective G.mulVec := by
    intro w
    obtain ⟨c, hc⟩ := hsurj w
    refine ⟨aeval D ((degreeLTEquiv k n).symm c : k[X]) *ᵥ x0, ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hc
    rw [Matrix.mulVec_mulVec, ← aeval_mul_eq_mul_aeval M G D h, ← Matrix.mulVec_mulVec]
    exact hc
  have hu : IsUnit G := Matrix.mulVec_surjective_iff_isUnit.mp hGs
  exact (Matrix.isUnit_iff_isUnit_det G |>.mp hu).ne_zero

/-- A product over a finset with two distinct members, all factors monic of positive degree,
is not irreducible. -/
theorem not_irreducible_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → k[X])
    (hq : ∀ i ∈ s, (q i).Monic ∧ 0 < (q i).natDegree) {i0 i1 : ι} (hi0 : i0 ∈ s)
    (hi1 : i1 ∈ s) (hne : i0 ≠ i1) : ¬ Irreducible (∏ i ∈ s, q i) := by
  intro hirr
  rw [← Finset.mul_prod_erase s q hi0] at hirr
  have hnu0 : ¬ IsUnit (q i0) := by
    rw [(hq i0 hi0).1.isUnit_iff]
    intro h1
    have := (hq i0 hi0).2
    rw [h1, natDegree_one] at this
    exact lt_irrefl _ this
  have hmon : ∀ i ∈ s.erase i0, (q i).Monic := fun i hi => (hq i (Finset.mem_of_mem_erase hi)).1
  have hnu1 : ¬ IsUnit (∏ i ∈ s.erase i0, q i) := by
    rw [(monic_prod_of_monic _ _ hmon).isUnit_iff]
    intro h1
    have hdeg := natDegree_prod_of_monic (s.erase i0) q hmon
    rw [h1, natDegree_one] at hdeg
    have hle : (q i1).natDegree ≤ ∑ i ∈ s.erase i0, (q i).natDegree :=
      Finset.single_le_sum (f := fun i => (q i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne.symm, hi1⟩)
    have := (hq i1 hi1).2
    omega
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact hnu0 h
  · exact hnu1 h

/-- A matrix that is block upper triangular for a block shape with at least two blocks has a
reducible characteristic polynomial. -/
theorem not_irreducible_charpoly_of_blockUpper (B : GeneralLinear.BlockShape n)
    (hB : 2 ≤ B.length) (M : Matrix (Fin n) (Fin n) k)
    (hM : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)),
      j < i → M (B.index i a) (B.index j b) = 0) : ¬ Irreducible M.charpoly := by
  have hidx : ∀ x : Fin n, B.index (B.coordinateBlock x) (B.indexEquiv.symm x).2 = x := by
    intro x
    change B.indexEquiv ⟨(B.indexEquiv.symm x).1, (B.indexEquiv.symm x).2⟩ = x
    simp
  have hcb : ∀ (i : Fin B.length) (a : Fin (B.size i)),
      B.coordinateBlock (B.index i a) = i := by
    intro i a
    change (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).1 = i
    simp
  have htri : M.BlockTriangular B.coordinateBlock := by
    intro x y hxy
    rw [← hidx x, ← hidx y]
    exact hM _ _ _ _ hxy
  rw [htri.charpoly]
  have hmem : ∀ i : Fin B.length, i ∈ Finset.image B.coordinateBlock Finset.univ := by
    intro i
    exact Finset.mem_image.mpr ⟨B.index i ⟨0, B.positive i⟩, Finset.mem_univ _, hcb _ _⟩
  apply not_irreducible_prod _ _ _ (hmem ⟨0, by omega⟩) (hmem ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  intro i _
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact Fintype.card_pos_iff.mpr ⟨⟨B.index i ⟨0, B.positive i⟩, hcb _ _⟩⟩

end Langlands.IrreducibleCharpoly
