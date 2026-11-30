import Langlands.BushnellKutzko.PrincipalOrderConjugacy
import Mathlib.Order.Int.LeastGreatest

/-! # The lattices of a hereditary order -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.LatticeChain

universe uO uK uF uV

section Reindex

variable {O : Type uO} {K : Type uK} {V : Type uV} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- Shift the indexing origin of a lattice chain. -/
def shiftIndex (L : LatticeChain O K V) (d : ℤ) : LatticeChain O K V where
  lattice i := L.lattice (i + d)
  isLattice i := L.isLattice (i + d)
  lattice_succ_lt i := by simpa only [add_right_comm i 1 d] using L.lattice_succ_lt (i + d)
  exists_period := by
    refine ⟨L.period, L.period_pos, fun i => ?_⟩
    simpa only [add_right_comm i (L.period : ℤ) d] using L.lattice_add_period (i + d)

end Reindex

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

/-- A lattice preserved by every element of a lattice-chain order belongs to the chain. -/
theorem exists_lattice_eq_of_order_stable (L M : LatticeChain 𝒪[F] F V) (j : ℤ)
    (hM : ∀ x ∈ L.order, ∀ v ∈ M.lattice j, x v ∈ M.lattice j) :
    ∃ i, M.lattice j = L.lattice i := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨a, ha⟩ := (M.shiftIndex j).exists_lattice_zero_le hπ L
  obtain ⟨b, hb⟩ := L.exists_le_lattice_zero hπ (M.shiftIndex j)
  simp only [shiftIndex, zero_add] at ha
  simp only [shiftIndex, zero_add] at hb
  obtain ⟨i, hi, himax⟩ := Int.exists_greatest_of_bdd
    (P := fun i => M.lattice j ≤ L.lattice i)
    ⟨b, fun k hk => le_of_not_gt fun h => (L.strictAnti h).not_ge (hb.trans hk)⟩ ⟨a, ha⟩
  have hnext : ¬ M.lattice j ≤ L.lattice (i + 1) := fun h => by have := himax (i + 1) h; omega
  obtain ⟨v, hv, hnv⟩ := IsConcreteLE.not_le_iff_exists.mp hnext
  obtain ⟨n, w, hw⟩ := exists_basis_splits hπ L
  obtain ⟨k, hk⟩ : ∃ k, w.repr v k • w k ∉ L.lattice (i + 1) := by
    by_contra! h
    exact hnv ((L.mem_lattice_iff_of_splits w hw _ _).2 h)
  let c := w.repr v k
  let x := c • w k
  have hx : x ∈ L.lattice i := (L.mem_lattice_iff_of_splits w hw _ _).1 (hi hv) k
  have hx' : x ∉ L.lattice (i + 1) := hk
  have hxn : x ≠ 0 := fun h => hx' (h ▸ zero_mem _)
  have hc : c ≠ 0 := fun h => hxn (by simp [x, h])
  have hindex : L.index hπ x = i := by
    have hlo := (L.mem_iff_le_index hπ hxn i).1 hx
    have hhi : ¬ i + 1 ≤ L.index hπ x := fun h => hx' ((L.mem_iff_le_index hπ hxn (i + 1)).2 h)
    omega
  have hxM : x ∈ M.lattice j := by
    let p : Module.End F V := (w.coord k).smulRight (w k)
    have hp : p ∈ L.order := L.mem_order.mpr fun t z hz =>
      (L.mem_lattice_iff_of_splits w hw t z).1 hz k
    exact hM p hp v hv
  refine ⟨i, le_antisymm hi fun y hy => ?_⟩
  by_cases hyn : y = 0
  · simp [hyn]
  let m : Module.End F V := (w.coord k).smulRight (c⁻¹ • y)
  have hm : m ∈ L.order := by
    apply L.mem_order.mpr
    intro t z hz
    have hproj := (L.mem_lattice_iff_of_splits w hw t z).1 hz k
    let d := w.repr z k * c⁻¹
    have hdx : d • x ∈ L.lattice t := by
      simpa only [d, x, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one] using hproj
    change w.repr z k • (c⁻¹ • y) ∈ L.lattice t
    rw [smul_smul]
    change d • y ∈ L.lattice t
    rw [L.smul_mem_lattice_iff_index hπ hxn, hindex] at hdx
    rw [L.smul_mem_lattice_iff_index hπ hyn]
    have hiy := (L.mem_iff_le_index hπ hyn i).1 hy
    exact hdx.imp_right fun ht => ht.trans (add_le_add_left hiy _)
  have hmx : m x = y := by
    change w.repr (c • w k) k • (c⁻¹ • y) = y
    simp [smul_smul, hc]
  rw [← hmx]
  exact hM m hm x hxM

/-- Two chains of lattices with the same hereditary order differ by an integer shift. -/
theorem exists_indexShift_of_order_eq {L M : LatticeChain 𝒪[F] F V}
    (h : L.order = M.order) : ∃ d : ℤ, ∀ j, M.lattice j = L.lattice (j + d) := by
  classical
  have hM (j : ℤ) : ∃ i, M.lattice j = L.lattice i :=
    L.exists_lattice_eq_of_order_stable M j fun x hx => M.mem_order.mp (h ▸ hx) j
  choose f hf using hM
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := M.exists_lattice_eq_of_order_stable L i
      (fun x hx => L.mem_order.mp (h.symm ▸ hx) i)
    exact ⟨j, L.injective ((hf j).symm.trans hj.symm)⟩
  have hmono : StrictMono f := by
    intro i j hij
    have hlt := M.strictAnti hij
    rw [hf, hf] at hlt
    by_contra! hle
    exact hlt.not_ge (L.antitone hle)
  have hsucc (j : ℤ) : f (j + 1) = f j + 1 := by
    have hlt := hmono (show j < j + 1 by omega)
    obtain ⟨k, hk⟩ := hsurj (f j + 1)
    have hjk : j < k := hmono.lt_iff_lt.mp (by omega)
    have hk' := hmono.monotone (show j + 1 ≤ k by omega)
    omega
  let t : ℤ → ℤ := fun j => f j - j
  have ht (j : ℤ) : t (j + 1) = t j := by dsimp [t]; rw [hsucc]; omega
  have hinc : Monotone t := monotone_int_of_le_succ fun j => (ht j).ge
  have hdec : Antitone t := antitone_int_of_succ_le fun j => (ht j).le
  have hconst (j : ℤ) : t j = t 0 := by
    obtain hj | hj := le_total j 0
    · exact le_antisymm (hinc hj) (hdec hj)
    · exact le_antisymm (hdec hj) (hinc hj)
  refine ⟨f 0, fun j => (hf j).trans ?_⟩
  congr 1
  have hj := hconst j
  dsimp [t] at hj
  omega

end Langlands.BushnellKutzko.LatticeChain
