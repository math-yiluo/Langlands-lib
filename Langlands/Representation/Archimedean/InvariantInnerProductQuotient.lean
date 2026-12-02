import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Invariant inner products on quotients

If a finite-dimensional complex inner product space `N` maps linearly onto `F`, and operators
`T_i` on `N` are skew-Hermitian and lie over operators `U_i` on `F`, then `F` carries an inner
product for which every `U_i` is skew-Hermitian: identify `F` with the orthogonal complement of
the kernel, which the `T_i` preserve.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.InvariantInnerProduct

/-- **Skew-Hermitian operators descend along surjections.** Let `c` be an inner product on a
finite-dimensional complex vector space `N`, let `f : N → F` be a surjective linear map, and let
`T_i` be operators on `N`, skew-Hermitian for `c`, with `f ∘ T_i = U_i ∘ f`. Then `F` has an
inner product for which every `U_i` is skew-Hermitian. -/
theorem exists_core_of_surjective {N F : Type*} [AddCommGroup N] [Module ℂ N]
    [FiniteDimensional ℂ N] [AddCommGroup F] [Module ℂ F] (c : InnerProductSpace.Core ℂ N)
    (f : N →ₗ[ℂ] F) (hf : Function.Surjective f) {ι : Type*} (T : ι → Module.End ℂ N)
    (U : ι → Module.End ℂ F) (hTU : ∀ i y, f (T i y) = U i (f y))
    (hskew : ∀ i y z, c.inner (T i y) z + c.inner y (T i z) = 0) :
    ∃ h : InnerProductSpace.Core ℂ F, ∀ i u w, h.inner (U i u) w + h.inner u (U i w) = 0 := by
  let : InnerProductSpace.Core ℂ N := c
  let : NormedAddCommGroup N := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ N := InnerProductSpace.ofCore c.toCore
  have hinner : ∀ y z : N, inner ℂ y z = c.inner y z := fun _ _ => rfl
  set K : Submodule ℂ N := LinearMap.ker f with hKdef
  have hK : ∀ i, ∀ y ∈ K, T i y ∈ K := by
    intro i y hy
    rw [hKdef, LinearMap.mem_ker] at hy ⊢
    rw [hTU, hy, map_zero]
  have hKo : ∀ i, ∀ z ∈ Kᗮ, T i z ∈ Kᗮ := by
    intro i z hz
    rw [Submodule.mem_orthogonal] at hz ⊢
    intro y hy
    have h1 := hskew i y z
    rw [← hinner, ← hinner, hz _ (hK i y hy), zero_add] at h1
    exact h1
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  let e : Kᗮ →ₗ[ℂ] F := f ∘ₗ Kᗮ.subtype
  have he : Function.Bijective e := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      have hzK : (z : N) ∈ K := hz
      have : (z : N) ∈ K ⊓ Kᗮ := Submodule.mem_inf.mpr ⟨hzK, z.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
      exact Subtype.ext this
    · intro u
      obtain ⟨y, rfl⟩ := hf u
      have hy : y ∈ K ⊔ Kᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
        exact Submodule.mem_top
      obtain ⟨k, hk, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨⟨z, hz⟩, ?_⟩
      have hk' : f k = 0 := hk
      change f z = f (k + z)
      rw [map_add, hk', zero_add]
  let E : Kᗮ ≃ₗ[ℂ] F := LinearEquiv.ofBijective e he
  have hE : ∀ z : Kᗮ, E z = f z := fun _ => rfl
  have hET : ∀ i u, E.symm (U i u) = ⟨T i (E.symm u), hKo i _ (E.symm u).2⟩ := by
    intro i u
    rw [LinearEquiv.symm_apply_eq, hE]
    change U i u = f (T i (E.symm u : N))
    rw [hTU, ← hE, LinearEquiv.apply_symm_apply]
  refine ⟨{ inner := fun u w => inner ℂ (E.symm u : N) (E.symm w : N)
            conj_inner_symm := fun u w => inner_conj_symm _ _
            re_inner_nonneg := fun u => inner_self_nonneg
            add_left := fun u u' w => by
              simp only [map_add, Submodule.coe_add, inner_add_left]
            smul_left := fun u w r => by
              simp only [map_smul, Submodule.coe_smul, inner_smul_left]
            definite := fun u hu => by
              have h0 : (E.symm u : N) = 0 := inner_self_eq_zero.mp hu
              have h1 : E.symm u = 0 := Subtype.ext h0
              simpa using congrArg E h1 }, ?_⟩
  intro i u w
  change inner ℂ (E.symm (U i u) : N) (E.symm w : N) +
    inner ℂ (E.symm u : N) (E.symm (U i w) : N) = 0
  rw [hET, hET]
  exact hskew i _ _

end Langlands.Archimedean.InvariantInnerProduct
