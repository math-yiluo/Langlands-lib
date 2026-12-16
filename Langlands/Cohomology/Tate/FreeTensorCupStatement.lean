import Langlands.Cohomology.Tate.CupDefinitions
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Tate–Nakayama for free integral coefficients -/

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u

namespace Langlands.Tate

/-- A class with the finite class formation properties on every subgroup. -/
def IsTateClass {G : Type u} [Group G] [Fintype G]
    (A : Rep.{u} IntegralScalar.{u} G) (a : groupCohomology A 2) : Prop :=
  ∀ S : Subgroup G,
    IsZero (groupCohomology (Rep.res S.subtype A) 1) ∧
    addOrderOf ((groupCohomology.map S.subtype (𝟙 _) 2).hom a) = Nat.card S ∧
    ∀ y, ∃ m : ℤ, y = m • (groupCohomology.map S.subtype (𝟙 _) 2).hom a

/-- Left cup with a degree-two class, with the tensor factors in cup order. -/
noncomputable def tensorH2Cup {G : Type u} [Group G] [Fintype G]
    (A D : Rep.{u} IntegralScalar.{u} G) (n : ℤ) (a : groupCohomology A 2) :
    tateCohomology D n →ₗ[IntegralScalar.{u}] tateCohomology (A ⊗ D) (2 + n) :=
  tensorCup A D 2 n (((TateCohomology.isoGroupCohomology 2).app A).inv a)

/-- Tate–Nakayama for a free underlying integral module with arbitrary action. -/
def FreeTensorCupStatement : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (A D : Rep.{u} IntegralScalar.{u} G)
    [Module.Free IntegralScalar.{u} D] (a : groupCohomology A 2),
    IsTateClass A a → ∀ n : ℤ, Function.Bijective (tensorH2Cup A D n a)

end Langlands.Tate
