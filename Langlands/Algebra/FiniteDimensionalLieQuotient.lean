import Langlands.Algebra.ParabolicCoinvariantAction
import Langlands.Algebra.RankOneEnvelopingGeneration
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Noetherian.Basic

/-! # Simple quotients and central characters in finite dimension -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra

open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open Langlands.Algebra.UniversalEnveloping
  (quotientLieAction representationModule representationSubmodule)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- A nonzero finite-dimensional Lie representation has an irreducible quotient. -/
theorem exists_irreducibleLieQuotient (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (P : Submodule ℂ V) (hP : ∀ X : L, P ≤ P.comap (π X)),
      IsIrreducibleLieRepresentation (quotientLieAction π P hP) := by
  let := representationModule π
  let : IsScalarTower ℂ (U L) V := IsScalarTower.of_algebraMap_smul fun c v => by
    change lift ℂ π (algebraMap ℂ (U L) c) v = c • v
    rw [AlgHom.commutes]
    rfl
  let : IsNoetherian (U L) V := isNoetherian_of_tower ℂ (inferInstance : IsNoetherian ℂ V)
  obtain ⟨S, hS, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule (U L) V)).resolve_left
    bot_ne_top
  let P := S.restrictScalars ℂ
  have hP (X : L) : P ≤ P.comap (π X) := by
    intro v hv
    have hs := S.smul_mem (ι ℂ X) hv
    change lift ℂ π (ι ℂ X) v ∈ S at hs
    rwa [lift_ι_apply] at hs
  have hPt : P ≠ ⊤ := by
    intro h
    apply hS.1
    exact eq_top_iff.mpr fun v _ => (eq_top_iff.mp h) (by trivial : v ∈ (⊤ : Submodule ℂ V))
  refine ⟨P, hP, Submodule.Quotient.nontrivial_iff.mpr hPt, ?_⟩
  intro W hW
  let T := W.comap P.mkQ
  have hT (X : L) (v : V) (hv : v ∈ T) : π X v ∈ T :=
    hW X (P.mkQ v) hv
  let R := representationSubmodule π T hT
  have hSR : S ≤ R := by
    intro v hv
    change (Submodule.Quotient.mk v : V ⧸ P) ∈ W
    rw [(Submodule.Quotient.mk_eq_zero P).mpr hv]
    exact W.zero_mem
  by_cases heq : S = R
  · left
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    have hv : v ∈ R := hw
    have hvS : v ∈ S := heq ▸ hv
    change P.mkQ v = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr hvS
  · right
    have htop : R = ⊤ := hS.2 _ (lt_of_le_of_ne hSR heq)
    apply eq_top_iff.mpr
    intro w _
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    have hv : v ∈ R := htop ▸ Submodule.mem_top
    exact hv

private theorem exists_central_algebraMap (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation π) (z : Subalgebra.center ℂ (U L)) :
    ∃ c : ℂ, lift ℂ π z = algebraMap ℂ (Module.End ℂ V) c := by
  let A := lift ℂ π z
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  have hInv (X : L) (v : V) (hv : v ∈ A.eigenspace c) : π X v ∈ A.eigenspace c := by
    have hcomm : A * π X = π X * A := by
      rw [← lift_ι_apply ℂ π, ← map_mul, ← map_mul]
      exact congrArg (lift ℂ π) ((Subalgebra.mem_center_iff.mp z.2 (ι ℂ X)).symm)
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hv, map_smul]
  have htop := (hirr.2 _ hInv).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
  exact ⟨c, LinearMap.ext fun v => Module.End.mem_eigenspace_iff.mp
    (htop ▸ Submodule.mem_top : v ∈ A.eigenspace c)⟩

private theorem exists_lieCentralCharacter (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation π) :
    ∃ χ : Subalgebra.center ℂ (U L) →ₐ[ℂ] ℂ,
      ∀ z : Subalgebra.center ℂ (U L), lift ℂ π z = χ z • 1 := by
  choose c hc using exists_central_algebraMap π hirr
  let a := (lift ℂ π).comp (Subalgebra.center ℂ (U L)).val
  have h (z : Subalgebra.center ℂ (U L)) : a z = algebraMap ℂ (Module.End ℂ V) (c z) := hc z
  have hinj := (algebraMap ℂ (Module.End ℂ V)).injective
  let χ : Subalgebra.center ℂ (U L) →ₐ[ℂ] ℂ :=
    { toFun := c
      map_one' := hinj (by rw [← h, map_one, map_one])
      map_zero' := hinj (by rw [← h, map_zero, map_zero])
      map_mul' := fun x y => hinj (by rw [← h, map_mul, h, h, map_mul])
      map_add' := fun x y => hinj (by rw [← h, map_add, h, h, map_add])
      commutes' := fun x => hinj (by rw [← h, AlgHom.commutes]; rfl) }
  exact ⟨χ, fun z => by rw [hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

/-- The centre character of a finite-dimensional irreducible complex Lie representation. -/
def lieCentralCharacter (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation π) : Subalgebra.center ℂ (U L) →ₐ[ℂ] ℂ :=
  (exists_lieCentralCharacter π hirr).choose

theorem lift_eq_lieCentralCharacter_smul (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : IsIrreducibleLieRepresentation π) (z : Subalgebra.center ℂ (U L)) :
    lift ℂ π z = lieCentralCharacter π hirr z • 1 :=
  (exists_lieCentralCharacter π hirr).choose_spec z

end Langlands.Algebra
