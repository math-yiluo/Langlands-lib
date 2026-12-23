import Langlands.Ngo.Nonstandard.CapTransport
import Langlands.Algebra.CanonicalReynolds

/-! # Monodromy on the perverse columns of a support row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped DirectSum
open Representation

namespace Langlands.Ngo.Nonstandard

variable {F G : Type*} [Field F] [Group G] {D : ℤ → Type*}
    [∀ k, AddCommGroup (D k)] [∀ k, Module F (D k)] (ρ : ∀ k, Representation F G (D k))

/-- The column of index `k` in a direct sum representation, with its induced action. -/
def rowColumn (k : ℤ) : Subrepresentation (Representation.directSum ρ) where
  toSubmodule := LinearMap.range (DirectSum.lof F ℤ D k)
  apply_mem_toSubmodule g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ρ k g x, (DirectSum.lmap_lof (fun i => ρ i g) k x).symm⟩

/-- The columns give a decomposition into homogeneous subspaces. -/
@[instance_reducible] def rowDecomposition : DirectSum.Decomposition (fun k => (rowColumn ρ k).toSubmodule) := by
  let f : ∀ k, D k →ₗ[F] (rowColumn ρ k).toSubmodule := fun k =>
    (DirectSum.lof F ℤ D k).rangeRestrict
  refine DirectSum.Decomposition.ofLinearMap _ (DirectSum.lmap f) ?_ ?_
  · apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lmap_lof,
      DirectSum.coeLinearMap_lof]
    rfl
  · apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
    obtain ⟨_, y, rfl⟩ := x
    exact DirectSum.lmap_lof f k y

theorem rowColumn_semisimple (k : ℤ) (ss : IsSemisimpleRepresentation (ρ k)) :
    IsSemisimpleRepresentation (rowColumn ρ k).toRepresentation := by
  let f : D k →ₗ[F] (rowColumn ρ k).toSubmodule := (DirectSum.lof F ℤ D k).rangeRestrict
  refine Langlands.Algebra.CanonicalReynolds.isSemisimpleRepresentation_of_surjective
    (ρ := ρ k) f ?_ ?_
  · intro g x
    apply Subtype.ext
    exact (DirectSum.lmap_lof (fun i => ρ i g) k x).symm
  · rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩

variable {V W N Γ : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    [Module (ExteriorAlgebra F W) (⨁ k, D k)] [IsScalarTower F (ExteriorAlgebra F W) (⨁ k, D k)]
    [Module.Free (ExteriorAlgebra F W) (⨁ k, D k)]
    [AddCommGroup N] [Module F N] [Module (ExteriorAlgebra F V) N]
    [IsScalarTower F (ExteriorAlgebra F V) N] [Module.Finite F N] [Group Γ]

/-- Transfer freeness from the sum with its columnwise action. The hypothesis
on cap degrees is tested on inputs in a single column. -/
theorem HasCapTransport.free_of_columns (φ : Γ →* G) (τ : Representation F G W)
    (ss : ∀ k, IsSemisimpleRepresentation (ρ k))
    (low : ∀ (w : W) (k : ℤ) (x : D k), ∃ y : D (k - 1),
      ExteriorAlgebra.ι F w • DirectSum.of D k x = DirectSum.of D (k - 1) y)
    (eqv : ∀ (g : G) (w : W) (x : ⨁ k, D k),
      Representation.directSum ρ g (ExteriorAlgebra.ι F w • x) =
        ExteriorAlgebra.ι F (τ g w) • Representation.directSum ρ g x)
    {i : V →ₗ[F] W} (h : HasCapTransport ((Representation.directSum ρ).comp φ) i N)
    (hi : Function.Injective i) (fixed : ∀ g v, τ (φ g) (i v) = i v)
    (split : ∃ U : Submodule F W, IsCompl (LinearMap.range i) U ∧
      ∀ g w, w ∈ U → τ (φ g) w ∈ U) : Module.Free (ExteriorAlgebra F V) N := by
  let : DirectSum.Decomposition (fun k => (rowColumn ρ k).toSubmodule) := rowDecomposition ρ
  refine h.free_of_monodromy φ τ _ (rowColumn ρ) (fun k => rowColumn_semisimple ρ k (ss k))
    ?_ eqv hi fixed split
  rintro w k _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := low w k x
  exact ⟨y, hy.symm⟩

end Langlands.Ngo.Nonstandard
