import Langlands.Algebra.CanonicalReynolds
import Langlands.Algebra.ReynoldsCovariants

/-! # Finite covariants of a semisimple group action -/

set_option autoImplicit false

namespace Langlands.Algebra.CanonicalReynolds

variable {k G A V : Type*} [Field k] [Group G] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {ρ : Representation k G A} (hρ : IsMultiplicative ρ) (σ : Representation k G V)
  (hcov : ∀ (g : G) (a : A) (v : V), σ g (a • v) = (ρ g a) • (σ g v))

local notation "B" => invariantSubalgebra hρ

/-- Invariant vectors as a module over the invariant coefficient algebra. -/
def invariantSubmodule : Submodule B V where
  carrier := σ.invariants
  zero_mem' := σ.invariants.zero_mem
  add_mem' := σ.invariants.add_mem
  smul_mem' a v hv := by
    change (a : A) • v ∈ σ.invariants
    exact (Representation.mem_invariants σ _).mpr fun g ↦ by
      rw [hcov, apply_of_mem_invariants a.property, apply_of_mem_invariants hv]

variable [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]

include hcov in
theorem reynolds_smul_invariant (a : A) {v : V} (hv : v ∈ σ.invariants) :
    reynolds σ (a • v) = (reynolds ρ a) • v := by
  let T : A →ₗ[k] V := (LinearMap.id : A →ₗ[k] A).smulRight v
  have hT (g : G) (b : A) : T (ρ g b) = σ g (T b) := by
    change (ρ g b) • v = σ g (b • v)
    rw [hcov, apply_of_mem_invariants hv]
  exact (map_reynolds T hT a).symm

omit [ρ.IsSemisimpleRepresentation] in
include hcov in
theorem reynolds_invariant_smul {a : A} (ha : a ∈ ρ.invariants) (v : V) :
    reynolds σ (a • v) = a • (reynolds σ v) := by
  let T : Module.End k V := DistribSMul.toLinearMap k V a
  have hT (g : G) (w : V) : T (σ g w) = σ g (T w) := by
    change a • σ g w = σ g (a • w)
    rw [hcov, apply_of_mem_invariants ha]
  exact (map_reynolds T hT v).symm

/-- The two Reynolds operators give compatible coefficient and module
projections to the invariants. -/
noncomputable def invariantReynoldsPair : ReynoldsPair B A V (invariantSubmodule hρ σ hcov) where
  coefficient :=
    { toFun := fun a ↦ ⟨reynolds ρ a, reynolds_mem_invariants a⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (reynolds ρ) a b)
      map_smul' := fun a b ↦ Subtype.ext (reynolds_mul_left hρ a.property b) }
  projection :=
    { toFun := fun v ↦ ⟨reynolds σ v, reynolds_mem_invariants v⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (reynolds σ) v w)
      map_smul' := fun a v ↦ Subtype.ext (reynolds_invariant_smul σ hcov a.property v) }
  projection_fixed v := Subtype.ext (reynolds_of_mem_invariants v.property)
  projection_smul a v := Subtype.ext (reynolds_smul_invariant σ hcov a v.property)

/-- The module of invariants of an equivariant Noetherian module is
finite over the invariant algebra when both group actions are semisimple. -/
theorem moduleFinite_invariantSubmodule [IsNoetherian A V] :
    Module.Finite B (invariantSubmodule hρ σ hcov) :=
  (invariantReynoldsPair hρ σ hcov).moduleFinite

end Langlands.Algebra.CanonicalReynolds
