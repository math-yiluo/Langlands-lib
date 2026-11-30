import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Tactic.ExactModProofs

/-!
# The proper exchange of the vanishing-cycles triangles

For a morphism `φ` of the trait models of two strict charts with total morphism `a`, special-fibre
morphism `a'` and commutative special-fibre square `sq`, the square formed by specialization
and the two prescribed components (the base change map of `sq` and the pushforward exchange of
nearby cycles of `φ`) commutes (`chartSpecialization_pushforwardExchange`). Since `Ra'_*` is a
triangulated functor, the image under `Ra'_*` of the vanishing-cycles triangle of `K` is
distinguished, so the commutative square extends to a morphism of distinguished triangles
(`exists_vanishingCyclesProperExchange`), whose third component is invertible when the first two
are (`isIso_hom₃_of_vanishingCyclesProperExchange`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
  {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
  {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)}
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

section Abstract

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A commutative square on the first morphisms of two distinguished triangles extends to a
morphism of triangles with the two prescribed components. -/
theorem exists_triangle_hom_of_comm {T₁ T₂ : Triangle C} (h₁ : T₁ ∈ distTriang C)
    (h₂ : T₂ ∈ distTriang C) (u : T₁.obj₁ ⟶ T₂.obj₁) (v : T₁.obj₂ ⟶ T₂.obj₂)
    (comm : T₁.mor₁ ≫ v = u ≫ T₂.mor₁) : ∃ θ : T₁ ⟶ T₂, θ.hom₁ = u ∧ θ.hom₂ = v := by
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ u v comm
  exact ⟨Triangle.homMk _ _ u v c comm hc₁ hc₂, rfl, rfl⟩

end Abstract

/-- The vanishing-cycles triangle of a complex on a strict chart is distinguished. -/
theorem chartVanishingTriangle_distinguished {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartVanishingTriangle Λ f K ∈ distTriang _ :=
  chosenCoconeTriangle_distinguished _

/-- The image under `Ra'_*` of the vanishing-cycles triangle of a complex is distinguished. -/
theorem mapTriangle_chartVanishingTriangle_distinguished
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K) ∈ distTriang _ :=
  (R((a')_*⟦Λ⟧)).map_distinguished _ (chosenCoconeTriangle_distinguished _)

/-- The square of specialization, the base change map of `sq` and the pushforward exchange of
nearby cycles of `φ`, written with the first morphisms of the two triangles. -/
theorem chartVanishingTriangle_mor₁_comp_pushforwardExchange
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    (chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K)).mor₁ ≫ (φ.pushforwardExchange Λ).app K =
      (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
        (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ≫
      ((R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K)).mor₁ :=
  chartSpecialization_pushforwardExchange Λ f₁ f₂ φ hφ sq K

/-- The vanishing-cycles triangle of `Ra_* K` has a proper exchange to `Ra'_*` of the
vanishing-cycles triangle of `K`: a morphism of triangles whose first component is the base
change map of the special-fibre square `sq` and whose second component is the pushforward
exchange of nearby cycles of `φ`. -/
theorem exists_vanishingCyclesProperExchange
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    ∃ θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
        (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K),
      θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
        (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
      θ.hom₂ = (φ.pushforwardExchange Λ).app K :=
  exists_triangle_hom_of_comm (chartVanishingTriangle_distinguished Λ f₂ _)
    (mapTriangle_chartVanishingTriangle_distinguished Λ K) _ _
    (chartVanishingTriangle_mor₁_comp_pushforwardExchange Λ φ hφ sq K)

/-- The existence of a proper exchange of triangles, stated with
`IsVanishingCyclesProperExchange`. -/
theorem exists_isVanishingCyclesProperExchange
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))) :
    ∃ θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
        (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K),
      IsVanishingCyclesProperExchange Λ φ sq K θ := by
  unfold IsVanishingCyclesProperExchange
  exact_mod_proofs exists_vanishingCyclesProperExchange Λ φ hφ sq K

/-- The third component of a morphism between the vanishing-cycles triangle of `Ra_* K` and
`Ra'_*` of the vanishing-cycles triangle of `K` is invertible when the first two components are. -/
theorem isIso_hom₃_of_vanishingCyclesProperExchange
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K))
    (h₁ : IsIso θ.hom₁) (h₂ : IsIso θ.hom₂) : IsIso θ.hom₃ :=
  isIso₃_of_isIso₁₂ θ (chartVanishingTriangle_distinguished Λ f₂ _)
    (mapTriangle_chartVanishingTriangle_distinguished Λ K) h₁ h₂

end Langlands.Henniart.Laumon
