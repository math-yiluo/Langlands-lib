import Langlands.Geometry.FormalGroup.DieudonneIntegralReflection
import Langlands.AbelianScheme.HomIsocrystalInjectivity

/-! # Restricting rational Dieudonné maps to integral modules -/

universe u

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands

namespace DieudonneModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)

/-- A Frobenius-equivariant linear map on rational spaces which preserves the
integral modules is the scalar extension of a Dieudonné homomorphism. -/
theorem exists_hom_of_integral {M N : DieudonneModule p k}
    (φ : M.RationalSpace →ₗ[L] N.RationalSpace)
    (hF : ∀ z, N.rationalFrobenius (φ z) = φ (M.rationalFrobenius z))
    (h : ∀ x : M.X, ∃ y : N.X, φ (1 ⊗ₜ[W] x) = 1 ⊗ₜ[W] y) :
    ∃ u : M.Hom N, φ = (isocrystalMap u).toLinearMap := by
  let i := TensorProduct.mk W L N.X 1
  have hi : Function.Injective i := Module.Flat.tensorProduct_mk_injective W N.X L
  let ψ := (φ.restrictScalars W).comp (TensorProduct.mk W L M.X 1)
  choose g hg using h
  have hg' (x : M.X) : i (g x) = ψ x := (hg x).symm
  let t : M.X →ₗ[W] N.X :=
    { toFun := g
      map_add' x y := by apply hi; rw [hg', map_add, map_add, hg', hg']
      map_smul' a x := by apply hi; rw [hg', map_smul, map_smul, hg', RingHom.id_apply] }
  have ht (x : M.X) : φ (1 ⊗ₜ[W] x) = 1 ⊗ₜ[W] t x := hg x
  have htF (x : M.X) : t (M.F x) = N.F (t x) := by
    apply hi
    have hx := hF (1 ⊗ₜ[W] x)
    rw [ht, rationalFrobenius_tmul, rationalFrobenius_tmul, map_one, ht] at hx
    exact hx.symm
  have htV (x : M.X) : t (M.V x) = N.V (t x) := by
    have hFt : N.F (t (M.V x)) = N.F (N.V (t x)) := by
      rw [← htF, M.FV, map_smul, N.FV]
    apply smul_right_injective N.X (WittVector.p_nonzero p k)
    simpa only [N.VF] using congrArg N.V hFt
  refine ⟨⟨t, htF, htV⟩, ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, isocrystalMap_tmul]
  exact congrArg (a • ·) (ht x)

end DieudonneModule

namespace DieudonneRealization

/-- The integral Dieudonné modules detect integral morphisms of towers. -/
theorem exists_ofHom_of_rationalMap_integral : IntegralReflectionStatement.{u} := by
  intro p hp k hk hc hperf D G H f hf
  obtain ⟨u, hu⟩ := DieudonneModule.exists_hom_of_integral (D.rationalMap f)
    (D.rationalMap_intertwines f) hf
  obtain ⟨h, hh⟩ := (D.mapHom G H).surjective u
  refine ⟨h, D.rationalMap_injective ?_⟩
  rw [rationalMap_ofHom, hh, hu]

end DieudonneRealization

end Langlands
