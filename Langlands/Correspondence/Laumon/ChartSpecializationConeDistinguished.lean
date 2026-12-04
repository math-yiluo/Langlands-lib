import Langlands.Correspondence.Laumon.ChartSpecializationCone
import Langlands.CategoryTheory.DerivedConeDistinguished

/-!
# The functorial cone of specialization on a distinguished triangle

The functorial cone of specialization on a strict chart (`chartSpecializationCone`, module
`Langlands.Correspondence.Laumon.ChartSpecializationCone`) is the third vertex of the derived cone
triangle of the whiskered unit of `j^* ⊣ j_*`. By `exists_distinguished_derivedConeTriangle`
(module `Langlands.CategoryTheory.DerivedConeDistinguished`), it sends the first two morphisms of
a distinguished triangle to the first two morphisms of a distinguished triangle.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The third vertices of the cone triangles of specialization send the first two morphisms of a
distinguished triangle to the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_chartConeTriangle
    {K₁ K₂ K₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
        (condensedRingObj Λ (traitNearbyModel ι f).total))} {g₁ : K₁ ⟶ K₂} {g₂ : K₂ ⟶ K₃}
    (hg : ∃ c, Triangle.mk g₁ g₂ c ∈ distTriang _) :
    ∃ c, Triangle.mk ((chartConeTriangle Λ f).map g₁).hom₃
      ((chartConeTriangle Λ f).map g₂).hom₃ c ∈ distTriang _ := by
  obtain ⟨c, hc⟩ := hg
  exact exists_distinguished_derivedConeTriangle (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
    (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)) _ hc

/-- The functorial cone of specialization on a strict chart sends the first two morphisms of a
distinguished triangle to the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_chartSpecializationCone
    {K₁ K₂ K₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
        (condensedRingObj Λ (traitNearbyModel ι f).total))} {g₁ : K₁ ⟶ K₂} {g₂ : K₂ ⟶ K₃}
    (hg : ∃ c, Triangle.mk g₁ g₂ c ∈ distTriang _) :
    ∃ c, Triangle.mk ((chartSpecializationCone Λ f h).functor.map g₁)
      ((chartSpecializationCone Λ f h).functor.map g₂) c ∈ distTriang _ :=
  exists_distinguished_chartConeTriangle Λ f hg

end Langlands.Henniart.Laumon
