import Langlands.Ngo.Nonstandard.FiniteRows
import Langlands.Ngo.Nonstandard.GradedCap
import Langlands.Ngo.Support.StrictLocalTateSplitting

/-! # Specialization from the generic row of a larger support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The monodromy and endomorphism data for a single pair of supports.
The generic point `y` belongs to the larger support and `x` is the
specialization. Only degree `k` at `y` is used. -/
def HasRowSpecialization (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    (B : ℤ → Heart ℓ X) (x y : X) (k : ℤ) (V W : Type (u+1))
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)] : Prop :=
  let D := fun n => stalkSpace ℓ (B n).obj y k
  ∃ (G : Type v) (_ : Group G) (Γ : Type w) (_ : Group Γ) (φ : Γ →* G)
    (τ : Representation (PadicAlgCl ℓ) G W) (ρ : ∀ n, Representation (PadicAlgCl ℓ) G (D n))
    (i : V →ₗ[PadicAlgCl ℓ] W),
    (∀ n, Representation.IsSemisimpleRepresentation (ρ n)) ∧
    (∀ g w (a : supportRow ℓ B y k),
      Representation.directSum ρ g (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • a) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ g w) • Representation.directSum ρ g a) ∧
    Function.Injective i ∧ (∀ g v, τ (φ g) (i v) = i v) ∧
    (∃ U : Submodule (PadicAlgCl ℓ) W, IsCompl (LinearMap.range i) U ∧
      ∀ g w, w ∈ U → τ (φ g) w ∈ U) ∧
    ∀ m, HasCapTransport ((Representation.directSum ρ).comp φ) i (supportRow ℓ B x m)

variable {B : ℤ → Heart ℓ X} {x y : X} {k : ℤ} {V W : Type (u+1)}
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]

/-- Source the split image from a strict local Tate specialization. The
monodromy of `W` must restrict to the action descended along `r`. -/
theorem HasRowSpecialization.of_tate {G : Type v} [Group G] {Γ : Type w} [Group Γ]
    (φ : Γ →* G) (τ : Representation (PadicAlgCl ℓ) G W)
    (ρ : ∀ n, Representation (PadicAlgCl ℓ) G (stalkSpace ℓ (B n).obj y k))
    (ss : ∀ n, Representation.IsSemisimpleRepresentation (ρ n))
    (eqv : ∀ g w (a : supportRow ℓ B y k),
      Representation.directSum ρ g (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • a) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ g w) • Representation.directSum ρ g a)
    {L M : Type*} [AddCommGroup L] [Module (PadicAlgCl ℓ) L]
    [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    {q : L →ₗ[PadicAlgCl ℓ] V} {r : M →ₗ[PadicAlgCl ℓ] W}
    {σ : L →ₗ[PadicAlgCl ℓ] M} {a : Γ → Module.End (PadicAlgCl ℓ) M}
    (tate : HasFixedSplitTateImage q r σ a) (desc : ∀ g z, r (a g z) = τ (φ g) (r z))
    (β : V →ₗ[PadicAlgCl ℓ] L) (lift : q.comp β = LinearMap.id)
    (tr : ∀ m, HasCapTransport ((Representation.directSum ρ).comp φ)
      ((r.comp σ).comp β) (supportRow ℓ B x m)) :
    HasRowSpecialization.{u,v,w} ℓ B x y k V W := by
  obtain ⟨inj, fixed, split⟩ := tate.2.2 (τ.comp φ) desc β lift
  exact ⟨G, inferInstance, Γ, inferInstance, φ, τ, ρ, _, ss, eqv, inj, fixed, split, tr⟩

/-- Transfer freeness of the larger generic row to each ordinary degree
at the specialization using the perverse splitting for finiteness. -/
theorem HasRowSpecialization.free [Module.Finite (PadicAlgCl ℓ) V] [Module.Finite (PadicAlgCl ℓ) W]
    [∀ m, IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    (h : HasRowSpecialization.{u,v,w} ℓ B x y k V W)
    {C : Db ℓ X} {P : ℤ → Heart ℓ X}
    {a : ∀ n : ℤ, (P n).obj⟦-n⟧ ⟶ C} {b : ∀ n : ℤ, C ⟶ (P n).obj⟦-n⟧}
    (sum : PerverseSum ℓ C P a b) (r : ∀ n, Retract (B n) (P n))
    (low : RowLowering ℓ B y k W)
    (fr : Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)) (m : ℤ) :
    Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m) := by
  obtain ⟨G, _, Γ, _, φ, τ, ρ, i, ss, eqv, hi, fixed, split, tr⟩ := h
  let : Module.Finite (PadicAlgCl ℓ) (supportRow ℓ B x m) := finite_supportRow sum r x m
  exact (tr m).free_of_columns ρ φ τ ss low eqv hi fixed split

end Langlands.Ngo.Nonstandard
