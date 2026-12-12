import Langlands.Geometry.FormalGroup.DieudonneModule
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.WittVector.Complete

/-! # Finite-length contravariant Dieudonné modules -/

noncomputable section

universe u

namespace Langlands

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

/-- The finite-length variant, allowing torsion over the Witt ring. -/
structure FiniteDieudonneModule where
  X : Type u
  [addCommGroup : AddCommGroup X]
  [module : Module W X]
  finiteLength : IsFiniteLength W X
  F : X →ₛₗ[(σ).toRingHom] X
  V : X →ₛₗ[(σ).symm.toRingHom] X
  FV : ∀ x, F (V x) = (p : W) • x
  VF : ∀ x, V (F x) = (p : W) • x

attribute [instance] FiniteDieudonneModule.addCommGroup FiniteDieudonneModule.module

namespace FiniteDieudonneModule

variable {p k}

/-- Compatibility with the two operators on a Witt-linear map. -/
def Intertwines (M N : FiniteDieudonneModule p k) (f : M.X →ₗ[W] N.X) : Prop :=
  (∀ x, f (M.F x) = N.F (f x)) ∧ ∀ x, f (M.V x) = N.V (f x)

/-- The additive group of morphisms. -/
def homGroup (M N : FiniteDieudonneModule p k) : AddSubgroup (M.X →ₗ[W] N.X) where
  carrier := {f | M.Intertwines N f}
  zero_mem' := ⟨fun _ => N.F.map_zero.symm, fun _ => N.V.map_zero.symm⟩
  add_mem' := by
    intro f g hf hg
    change M.Intertwines N f at hf
    change M.Intertwines N g at hg
    constructor
    · intro x
      simp only [LinearMap.add_apply, N.F.map_add, hf.1 x, hg.1 x]
    · intro x
      simp only [LinearMap.add_apply, N.V.map_add, hf.2 x, hg.2 x]
  neg_mem' := by
    intro f hf
    change M.Intertwines N f at hf
    constructor
    · intro x
      simp only [LinearMap.neg_apply, N.F.map_neg, hf.1 x]
    · intro x
      simp only [LinearMap.neg_apply, N.V.map_neg, hf.2 x]

/-- A morphism in finite Dieudonné theory. -/
abbrev Hom (M N : FiniteDieudonneModule p k) := ↥(homGroup M N)

/-- Isomorphism respecting Frobenius and Verschiebung. -/
def Isomorphic (M N : FiniteDieudonneModule p k) : Prop :=
  ∃ e : M.X ≃ₗ[W] N.X, M.Intertwines N e.toLinearMap

private local instance : RingHomSurjective (σ).toRingHom := ⟨(σ).surjective⟩

/-- The quotient by the image of the semilinear Frobenius. -/
abbrev FrobeniusQuotient (M : FiniteDieudonneModule p k) := M.X ⧸ LinearMap.range M.F

/-- Residue field scalars via the first Witt coordinate. -/
instance (M : FiniteDieudonneModule p k) : Module k M.FrobeniusQuotient := by
  letI : Module (W ⧸ Ideal.span {(p : W)}) M.FrobeniusQuotient :=
    ((Module.isTorsionBy_quotient_iff (LinearMap.range M.F) (p : W)).mpr
      fun x => ⟨M.V x, M.FV x⟩).module
  exact Module.compHom M.FrobeniusQuotient
    (WittVector.quotientPEquiv (p := p) (k := k)).symm.toRingHom

end FiniteDieudonneModule
end Langlands
