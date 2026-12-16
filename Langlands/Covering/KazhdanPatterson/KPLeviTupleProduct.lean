import Langlands.Covering.KazhdanPatterson.KPLeviLatticeParameter

/-! # Spherical lattice characters in Levi coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Langlands.KazhdanPatterson

open Multiplicative Langlands.Unramified

variable {k r : ℕ} {m : Fin k → ℕ} (e : (Σ i, Fin (m i + 1)) ≃ Fin (r + 1))
  (z : ∀ i, Fin (m i + 1) → ℂˣ)

/-- The tuple on the ambient diagonal with the specified block coordinates. -/
def kpLeviTuple (a : Fin (r+1)) : ℂˣ := z (e.symm a).1 (e.symm a).2

@[simp] theorem kpLeviTuple_apply (i : Fin k) (j : Fin (m i + 1)) :
    kpLeviTuple e z (e ⟨i,j⟩) = z i j :=
  congrArg (fun a : Σ i, Fin (m i + 1) => z a.1 a.2) (e.symm_apply_apply ⟨i,j⟩)

theorem kpLeviTuple_eulerPolynomial :
    (Eigenvalues.ofTuple (kpLeviTuple e z)).eulerPolynomial =
      ∏ i, (Eigenvalues.ofTuple (z i)).eulerPolynomial := by
  simp only [Eigenvalues.eulerPolynomial_ofTuple]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

theorem kpLeviTuple_latticeCharacter (b : Multiplicative (Fin (r+1) → ℤ)) :
    kpLatticeCharacter (kpLeviTuple e z) b =
      ∏ i, kpLatticeCharacter (z i) (ofAdd fun j => b.toAdd (e ⟨i,j⟩)) := by
  change ∏ a, kpLeviTuple e z a ^ b.toAdd a = ∏ i, ∏ j, z i j ^ b.toAdd (e ⟨i,j⟩)
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv e.symm _ _ (fun a => by simp [kpLeviTuple])

/-- The power cocharacter of a single coordinate. -/
def kpLatticeBasis (a : Fin (r+1)) : Multiplicative (Fin (r+1) → ℤ) := ofAdd (Pi.single a 1)

@[simp] theorem kpLatticeCharacter_basis (u : Fin (r+1) → ℂˣ) (a : Fin (r+1)) :
    kpLatticeCharacter u (kpLatticeBasis a) = u a := by
  change ∏ j, u j ^ (Pi.single a (1 : ℤ) : Fin (r+1) → ℤ) j = u a
  rw [Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]

theorem kpLatticeBasis_prod (b : Multiplicative (Fin (r+1) → ℤ)) :
    ∏ a, kpLatticeBasis a ^ b.toAdd a = b := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_prod, toAdd_zpow, Finset.sum_apply, Pi.smul_apply, kpLatticeBasis, toAdd_ofAdd]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]

namespace CoverSphericalModel

variable {F G Z : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Group G] [Group Z] (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)

/-- For a normalized semi-spherical coefficient the transformation law on one
power cocharacter at a time suffices, with the ambient half modulus. -/
theorem hasKPLatticeCoefficient_of_levi {Φ : G → ℂ} (h1 : Φ 1 = 1) (hΦ : M.IsSemiSpherical Φ)
    (h : ∀ i j g, let b := kpLatticeBasis (e ⟨i,j⟩)
      Φ (M.t b * g) = ((z i j * M.latticeModulus b : ℂˣ) : ℂ) * Φ g) :
    M.HasKPLatticeCoefficient (kpLeviTuple e z) Φ := by
  let ω := kpLatticeCharacter (kpLeviTuple e z) * M.latticeModulus
  let S : Subgroup (Multiplicative (Fin (r+1) → ℤ)) := {
    carrier := {b | ∀ g, Φ (M.t b * g) = (ω b : ℂ) * Φ g}
    one_mem' := by intro g; simp
    mul_mem' := by
      intro a b ha hb g
      rw [map_mul, map_mul, mul_assoc, ha, hb, Units.val_mul, mul_assoc]
    inv_mem' := by
      intro b hb g
      apply mul_left_cancel₀ (ω b).ne_zero
      rw [← hb, map_inv, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc,
        ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul] }
  have hbasis (a : Fin (r+1)) : kpLatticeBasis a ∈ S := by
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    intro g
    simp only [ω, MonoidHom.mul_apply, kpLatticeCharacter_basis, kpLeviTuple_apply]
    exact h i j g
  refine ⟨h1, hΦ, fun b => ?_⟩
  change b ∈ S
  rw [← kpLatticeBasis_prod b]
  exact S.prod_mem (fun i _ => S.zpow_mem (hbasis i) _)

end CoverSphericalModel

end Langlands.KazhdanPatterson
