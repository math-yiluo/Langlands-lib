import Langlands.Cohomology.Tate.FreeTensorCupStatement
import Langlands.Cohomology.Tate.NormZeroCocycle
import Langlands.Endoscopy.LocalDuality.Components

/-! # Tensor cohomology and torsion coinvariants -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory Tate groupCohomology
open scoped MonoidalCategory

universe u

/-- Read a representation over the lifted integers as a representation over `ℤ`. -/
def integralAction {G : Type u} [Group G] (D : Rep.{u} IntegralScalar.{u} G) :
    Representation ℤ G D where
  toFun g := (D.ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext x
    exact LinearMap.congr_fun (map_one D.ρ) x
  map_mul' g h := by
    ext x
    exact LinearMap.congr_fun (map_mul D.ρ g h) x

/-- The normalized class map identified by its value on every lift in the lattice. -/
def IsTensorClassMap {G : Type u} [Group G] [Fintype G]
    (A D : Rep.{u} IntegralScalar.{u} G) (a : cocycles₂ A)
    (e : TorsionCoinvariants (integralAction D) ≃+ H1 (A ⊗ D)) : Prop :=
  ∀ (ξ : TorsionCoinvariants (integralAction D)) (x : D),
    Representation.Coinvariants.mk (integralAction D) x = ξ.val →
    (∑ g : G, D.ρ g x) = 0 ∧
    ∃ z : cocycles₁ (A ⊗ D), z.val = normZeroCochain A D a x ∧ H1π _ z = e ξ

/-- The two finite cup results imply the normalized tensor description of first
cohomology, independent of the representative of the degree-two class. -/
def FiniteTensorStatement : Prop :=
  FreeTensorCupStatement.{u} → NormZeroCocycleStatement.{u} →
  ∀ (G : Type u) [Group G] [Fintype G] (A D : Rep.{u} IntegralScalar.{u} G)
    [Module.Free IntegralScalar.{u} D] [Module.Finite IntegralScalar.{u} D]
    (α : H2 A), IsTateClass A α →
    Finite (H1 (A ⊗ D)) ∧
    ∃! e : TorsionCoinvariants (integralAction D) ≃+ H1 (A ⊗ D),
      ∀ a : cocycles₂ A, H2π A a = α → IsTensorClassMap A D a e

end Langlands.Endoscopy.LocalDuality
