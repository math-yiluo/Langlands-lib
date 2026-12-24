import Langlands.Ngo.Nonstandard.FieldGerm
import Langlands.Ngo.Nonstandard.ResidueCaps
import Langlands.AlgebraicGeometry.CondensedQbarGaloisProof

/-! # Generic monodromy on columns cut out by sheaf morphisms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Support Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}} [TopologicalSpace.NoetherianSpace U]

/-- The unique linear representation transporting the geometric germs of a module. -/
def residueRepresentation (b : U) (N : Modules ℓ U) :
    Representation (PadicAlgCl ℓ) (ResidueGalois U b)
      ((CondensedQbarGeometricEvaluation.fiber ℓ U b).obj N) :=
  (((condensedQbarGalois ℓ).1 U b).1 N).choose

lemma residueRepresentation_isAction (b : U) (N : Modules ℓ U) :
    IsCondensedQbarGaloisAction ℓ U b N (residueRepresentation b N) :=
  (((condensedQbarGalois ℓ).1 U b).1 N).choose_spec.1

lemma residueRepresentation_apply (b : U) (N : Modules ℓ U) (σ : ResidueGalois U b)
    (z : (CondensedQbarGeometricEvaluation.fiber ℓ U b).obj N) :
    residueRepresentation b N σ z = residuePull b σ N z :=
  (residuePull_eq_action b N (residueRepresentation_isAction b N) σ z).symm

/-- Projection by a sheaf map intertwines the two residue actions. -/
lemma residueRepresentation_map (b : U) {M N : Modules ℓ U} (p : M ⟶ N)
    (σ : ResidueGalois U b) (z : (CondensedQbarGeometricEvaluation.fiber ℓ U b).obj M) :
    (CondensedQbarGeometricEvaluation.fiber ℓ U b).map p (residueRepresentation b M σ z) =
      residueRepresentation b N σ ((CondensedQbarGeometricEvaluation.fiber ℓ U b).map p z) :=
  ((condensedQbarGalois ℓ).1 U b).2.1 M N p _ _
    (residueRepresentation_isAction b M) (residueRepresentation_isAction b N) σ z

variable {Γ : Type w} [Group Γ] {G : Type v} [Group G]

/-- For projections induced by sheaf morphisms it suffices to realize the actions on the
individual target fibres simultaneously. -/
theorem RealizesResiduePull.of_projections (φ : Γ →* G)
    (b : U) (K : Heart ℓ U) (m : ℤ) {D : ℤ → Type (u+1)}
    [∀ n, AddCommGroup (D n)] [∀ n, Module (PadicAlgCl ℓ) (D n)]
    (ρ : ∀ n, Representation (PadicAlgCl ℓ) G (D n))
    (e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] ⨁ n, D n)
    (N : ℤ → Modules ℓ U) (p : ∀ n, (ordinary ℓ U m).obj K.obj ⟶ N n)
    (f : ∀ n, (CondensedQbarGeometricEvaluation.fiber ℓ U b).obj (N n) →ₗ[PadicAlgCl ℓ] D n)
    (pr : ∀ n z, e z n = f n ((CondensedQbarGeometricEvaluation.fiber ℓ U b).map (p n) z))
    (act : ∀ σ : ResidueGalois U b, ∃ γ : Γ, ∀ n z,
      f n (residueRepresentation b (N n) σ z) = ρ n (φ γ) (f n z)) :
    RealizesResiduePull b K m ((Representation.directSum ρ).comp φ) e := by
  apply RealizesResiduePull.of_columns φ b K m ρ e
  intro σ
  obtain ⟨γ, hγ⟩ := act σ
  refine ⟨γ, fun n z => ?_⟩
  rw [pr, pr, ← residueRepresentation_apply, residueRepresentation_map, hγ]

/-- In the native stalk coordinates the column action is automatic. The same element of
residue Galois acts on every column, with no assumption about semisimplicity. -/
theorem RealizesResiduePull.of_stalk_projections (b : U) (K : Heart ℓ U) (m : ℤ)
    (B : ℤ → Heart ℓ U) (k : ℤ)
    (e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B b k)
    (p : ∀ n, (ordinary ℓ U m).obj K.obj ⟶ (ordinary ℓ U k).obj (B n).obj)
    (pr : ∀ n z, e z n = (CondensedQbarGeometricEvaluation.fiber ℓ U b).map (p n) z) :
    RealizesResiduePull b K m
      (Representation.directSum fun n => residueRepresentation b ((ordinary ℓ U k).obj (B n).obj))
      e := by
  exact RealizesResiduePull.of_projections (MonoidHom.id (ResidueGalois U b)) b K m
    (D := fun n => stalkSpace ℓ (B n).obj b k)
    (fun n => residueRepresentation b ((ordinary ℓ U k).obj (B n).obj)) e
    (fun n => (ordinary ℓ U k).obj (B n).obj) p (fun _ => LinearMap.id) pr
    (fun σ => ⟨σ, fun _ _ => rfl⟩)

end Langlands.Ngo.Nonstandard
