import Langlands.MathlibBase

/-! # Torsion bounds for `ℤ_p`-modules and polynomials in intertwined operators

Three algebraic facts used to control eigenvalues of Frobenius on finite-level `ℓ`-adic
cohomology:

* a finitely generated `ℤ_p`-module has bounded `p`-power torsion
  (`exists_pow_smul_eq_zero_of_finite`);
* the kernel of a base change `M ⟶ ℚ̄_p ⊗_{ℤ_p} M` of a finitely generated `ℤ_p`-module consists
  of `p`-power torsion elements (`exists_pow_smul_eq_zero_of_isBaseChange`);
* an additive map intertwining two operators intertwines every integer polynomial in them
  (`map_aeval_apply`).
-/

namespace Langlands.Geometry.LambdaAdicTorsionBound

open Polynomial TensorProduct

section Torsion

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- **Bounded torsion.** A finitely generated `ℤ_p`-module has bounded `p`-power torsion: some
`pᵉ` kills every element killed by a power of `p`. -/
theorem exists_pow_smul_eq_zero_of_finite [Module.Finite ℤ_[p] M] :
    ∃ e : ℕ, ∀ x : M, (∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0) → (p : ℤ_[p]) ^ e • x = 0 := by
  classical
  let T := Submodule.torsion' ℤ_[p] M (Submonoid.powers (p : ℤ_[p]))
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  have hmem : ∀ y ∈ s, ∃ k : ℕ, (p : ℤ_[p]) ^ k • y = 0 := by
    intro y hy
    have hyT : y ∈ T := hs ▸ Submodule.subset_span hy
    obtain ⟨⟨a, ⟨k, rfl⟩⟩, ha⟩ := (Submodule.mem_torsion'_iff _ _).1 hyT
    exact ⟨k, ha⟩
  choose! n hn using hmem
  refine ⟨s.sup n, fun x hx => ?_⟩
  have hxT : x ∈ T := by
    obtain ⟨k, hk⟩ := hx
    exact (Submodule.mem_torsion'_iff _ _).2 ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
  rw [← hs] at hxT
  clear hx
  induction hxT using Submodule.span_induction with
  | mem y hy =>
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) hy), pow_add, mul_smul, hn y hy, smul_zero]
  | zero => exact smul_zero _
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_comm, hy, smul_zero]

/-- An element of `ℤ_p` killing `x`, if nonzero, gives a power of `p` killing `x`. -/
theorem exists_pow_smul_eq_zero_of_smul_eq_zero {a : ℤ_[p]} (ha : a ≠ 0)
    {x : M} (hx : a • x = 0) : ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0 := by
  refine ⟨a.valuation, ?_⟩
  rw [PadicInt.unitCoeff_spec ha, mul_smul] at hx
  have h := congrArg (fun t => ((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) • t) hx
  simp only [smul_zero] at h
  rwa [Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h

/-- `ℤ_p ⟶ ℚ̄_p` is injective. -/
theorem injective_algebraMap_padicAlgCl :
    Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)]
  exact (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])

/-- **The kernel of `M ⟶ ℚ̄_p ⊗_{ℤ_p} M` is `p`-power torsion.** For a finitely generated
`ℤ_p`-module `M` and a base change `f : M ⟶ N` to `ℚ̄_p`, every element of the kernel of `f` is
killed by a power of `p`. -/
theorem exists_pow_smul_eq_zero_of_isBaseChange [Module.Finite ℤ_[p] M] {N : Type*}
    [AddCommGroup N] [Module (PadicAlgCl p) N] [Module ℤ_[p] N]
    [IsScalarTower ℤ_[p] (PadicAlgCl p) N] {f : M →ₗ[ℤ_[p]] N}
    (hf : IsBaseChange (PadicAlgCl p) f) {x : M} (hx : f x = 0) :
    ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0 := by
  let M' := M ⧸ Submodule.torsion ℤ_[p] M
  let g : M →ₗ[ℤ_[p]] PadicAlgCl p ⊗[ℤ_[p]] M' :=
    (TensorProduct.mk ℤ_[p] (PadicAlgCl p) M' 1) ∘ₗ (Submodule.torsion ℤ_[p] M).mkQ
  have hg : g x = 0 := by
    rw [← hf.lift_eq g x, hx, map_zero]
  have hinj : Function.Injective (TensorProduct.mk ℤ_[p] (PadicAlgCl p) M' 1) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := M')
      (Algebra.linearMap ℤ_[p] (PadicAlgCl p)) injective_algebraMap_padicAlgCl
    have h2 : (TensorProduct.mk ℤ_[p] (PadicAlgCl p) M' 1 : M' → _) =
        (LinearMap.rTensor M' (Algebra.linearMap ℤ_[p] (PadicAlgCl p))) ∘
          (TensorProduct.lid ℤ_[p] M').symm := by
      ext m
      simp
    rw [h2]
    exact h1.comp (TensorProduct.lid ℤ_[p] M').symm.injective
  have hx' : (Submodule.torsion ℤ_[p] M).mkQ x = 0 := hinj (by rw [map_zero]; exact hg)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff] at hx'
  obtain ⟨⟨a, ha⟩, hax⟩ := hx'
  exact exists_pow_smul_eq_zero_of_smul_eq_zero (nonZeroDivisors.ne_zero ha) hax

end Torsion

section Polynomial

/-- **Intertwined operators.** If an additive map `Ψ : G ⟶ H` intertwines the linear
endomorphisms `a` of `G` and `b` of `H`, then it intertwines `Q(a)` and `Q(b)` for every integer
polynomial `Q`. -/
theorem map_aeval_apply {R₁ R₂ G H F : Type*} [Semiring R₁] [Semiring R₂] [AddCommGroup G]
    [AddCommGroup H] [Module R₁ G] [Module R₂ H] [FunLike F G H] [AddMonoidHomClass F G H]
    (Ψ : F) {a : Module.End R₁ G} {b : Module.End R₂ H} (h : ∀ y, Ψ (a y) = b (Ψ y))
    (Q : ℤ[X]) (y : G) : Ψ (aeval a Q y) = aeval b Q (Ψ y) := by
  induction Q using Polynomial.induction_on generalizing y with
  | C n =>
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, Module.End.intCast_apply,
      Module.End.intCast_apply, map_zsmul]
  | add P P' hP hP' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      hP, hP']
  | monomial n c hP =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval a), map_mul (aeval b), aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, hP, h]

/-- Two linear endomorphisms of the same additive group, over possibly different semirings, with
the same underlying map have the same integer polynomials. -/
theorem aeval_apply_congr {R₁ R₂ G : Type*} [Semiring R₁] [Semiring R₂] [AddCommGroup G]
    [Module R₁ G] [Module R₂ G] {a : Module.End R₁ G} {b : Module.End R₂ G} (h : ∀ y, a y = b y)
    (Q : ℤ[X]) (y : G) : aeval a Q y = aeval b Q y := by
  induction Q using Polynomial.induction_on generalizing y with
  | C n =>
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, Module.End.intCast_apply,
      Module.End.intCast_apply]
  | add P P' hP hP' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hP, hP']
  | monomial n c hP =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval a), map_mul (aeval b), aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, hP, h]

end Polynomial

end Langlands.Geometry.LambdaAdicTorsionBound
