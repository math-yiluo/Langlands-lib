import Langlands.Representation.Archimedean.HarishChandraPair

/-! # Scalar action and nonvanishing of relative cohomology -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] (P : HarishChandraPair K L)
  (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (k : K) (hk : ∀ x : L, P.ad k x = x) (c : ℂ) (hc : ∀ v : V, ρ k v = c • v)

include hk hc in
/-- If an element acts trivially on the Lie algebra and by a scalar on the
coefficients, nonzero relative cohomology forces that scalar to be one. -/
theorem scalar_eq_one_of_nontrivial_cohomology (q : ℕ)
    (h : Nontrivial (P.cohomology ρ π q)) : c = 1 := by
  by_contra hne
  have hz (f : P.cocycles ρ π q) : f = 0 := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    have he := f.property.1.2 k x
    change f.val (fun i => P.ad k (x i)) = ρ k (f.val x) at he
    simp only [hk, hc] at he
    have hzero : (c - 1) • f.val x = 0 := by
      rw [sub_smul, one_smul, ← he, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  letI : Subsingleton (P.cocycles ρ π q) :=
    ⟨fun f g => (hz f).trans (hz g).symm⟩
  have hs : Subsingleton (P.cohomology ρ π q) :=
    (Submodule.mkQ_surjective (P.coboundaries ρ π q)).subsingleton
  obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
  exact hxy (hs.elim x y)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

include hk hc in
/-- In tensor coefficients the two scalar actions must cancel. -/
theorem scalar_mul_eq_one_of_nontrivial_tensorCohomology
    (σ : Representation ℂ K W) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (d : ℂ) (hd : ∀ w : W, σ k w = d • w)
    (q : ℕ) (h : Nontrivial (P.tensorCohomology ρ π σ ξ q)) :
    c * d = 1 := by
  apply P.scalar_eq_one_of_nontrivial_cohomology (ρ.tprod σ) (lieTensorRepresentation π ξ)
    k hk (c * d) _ q h
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    change (ρ k v) ⊗ₜ[ℂ] σ k w = (c * d) • (v ⊗ₜ[ℂ] w)
    rw [hc, hd, TensorProduct.smul_tmul_smul]
  | add u v hu hv => rw [map_add, hu, hv, smul_add]

end Langlands.Archimedean.HarishChandraPair
