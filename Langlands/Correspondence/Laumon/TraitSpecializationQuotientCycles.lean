import Langlands.Correspondence.Laumon.TraitSpecializationLocalization
import Langlands.Correspondence.Laumon.ChartSpecializationCone
import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.CategoryTheory.DerivedConeTriangleQuotient

/-!
# Vanishing cycles of the quotient map of the arithmetic specialization triangle

On a strict chart, the third vertex of the cone triangle of specialization at `K` vanishes exactly
when specialization at `K` is invertible. For a distinguished triangle `T` with invertible
specialization at `T₁[1]`, the functorial cone of specialization therefore sends the second
morphism of `T` to an isomorphism (`Langlands.DerivedCone.isIso_derivedConeTriangle_map_mor₂`).
On the identity chart of the end trait this applies to the pullback of the specialization triangle
`Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶`. If specialization is invertible on `Lb^* Li^* (K[1])`, the quotient
map `K ⟶ Dj_! C` induces an isomorphism on the vanishing cycles of any system of functorial cones
whose cone is the cone of specialization (`isIso_coneSystem_map_traitSpecializationQuotient`).
The argument is analogous to the last step of the proof of Fu (2014), Lemma 4.1, which takes
Fourier-twisted nearby cycles of the distinguished triangle `K' ⟶ K ⟶ j_! RΦ_η(K) ⟶`; here the
functor is the cone of specialization on the identity chart, and the vanishing at the shifted first
vertex is an explicit hypothesis.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.CategoryTheory.FunctorialCone

variable {C : Type*} [_root_.CategoryTheory.Category C] {D : Type*}
  [_root_.CategoryTheory.Category D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G} (H : FunctorialCone α)
  {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (shiftFunctor D (1 : ℤ)).obj (F.obj X)}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D)

/-- A transported map is invertible exactly when the map of the functorial cone is. -/
theorem isIso_transportMap_iff {X Y : C} (g : X ⟶ Y) :
    IsIso (H.transportMap hd g) ↔ IsIso (H.functor.map g) := by
  unfold transportMap
  rw [isIso_comp_left_iff, isIso_comp_right_iff]

end Langlands.CategoryTheory.FunctorialCone

namespace Langlands.Henniart.Laumon

open Langlands.CategoryTheory (FunctorialCone)

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

include hW in
/-- The third vertex of the cone triangle of specialization at `K` vanishes exactly when
specialization at `K` is invertible. -/
theorem isZero_chartConeTriangle_obj₃_iff (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    IsZero ((chartConeTriangle Λ f).obj K).obj₃ ↔ IsIso (chartSpecialization Λ f K) :=
  (Triangle.isZero₃_iff_isIso₁ _ (chartConeTriangle_distinguished Λ f K)).trans
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk ((chartConeTriangleπ₁Iso Λ f).app K) ((chartConeTriangleπ₂Iso Λ f hW).app K)
        (NatTrans.congr_app (chartConeTriangle_mor₁ Λ f hW) K).symm))

/-- For a distinguished triangle `T` on the chart with invertible specialization at `T₁[1]`, the
functorial cone of specialization sends the second morphism of `T` to an isomorphism. -/
theorem isIso_chartSpecializationCone_map_mor₂ (T : Triangle (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))))
    (hT : T ∈ distTriang _) (h : IsIso (chartSpecialization Λ f (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso ((chartSpecializationCone Λ f hW).functor.map T.mor₂) :=
  Langlands.DerivedCone.isIso_derivedConeTriangle_map_mor₂ _ T hT
    ((isZero_chartConeTriangle_obj₃_iff Λ f hW _).2 h)

end Chart

section Trait

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The shift of the strict-chart pullback of `Lb^* Li^* K` is the strict-chart pullback of
`Lb^* Li^* (K[1])`, by the shift compatibilities of the three pullbacks. -/
def strictChartClosedPullbackShiftIso (K : DΛ[Λ, T₀]) :
    (shiftFunctor _ (1 : ℤ)).obj (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ K)) ≅
      strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ (K⟦(1 : ℤ)⟧)) :=
  ((L((strictChartProjection ι₀ f₀)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).symm.app _ ≪≫
    L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).mapIso
      (((L((b₀)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).symm.app _ ≪≫
        L((b₀)^*⟦Λ⟧).mapIso (((L((i₀)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).symm.app K))

/-- **The quotient map of the specialization triangle induces an isomorphism on vanishing
cycles**, for a system of functorial cones whose cone is the cone of specialization of the identity
chart, provided specialization is invertible on `Lb^* Li^* (K[1])`. -/
theorem isIso_coneSystem_map_traitSpecializationQuotient
    (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (S : VanishingCyclesConeSystem ι₀ f₀) (hS : S.cone Λ = chartSpecializationCone Λ f₀ hW)
    (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h))
    (hc : IsIso (nearbySpecialization Λ (ι := ι₀) f₀ (traitClosedPullback Λ (K⟦(1 : ℤ)⟧)))) :
    IsIso (S.toMaps.map Λ (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map
      (traitSpecializationQuotient Λ K h h₀))) := by
  have hT := L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map_distinguished _
    (traitSpecializationTriangle_distinguished Λ K h h₀)
  have h₁ : IsIso (chartSpecialization Λ f₀ ((shiftFunctor _ (1 : ℤ)).obj
      (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ K)))) :=
    (isIso_chartSpecialization_iff_of_iso Λ f₀ (strictChartClosedPullbackShiftIso Λ K)).2 hc
  have key := isIso_chartSpecializationCone_map_mor₂ Λ f₀ hW _ hT h₁
  refine (congrArg IsIso (VanishingCyclesConeSystem.toMaps_map S Λ _)).mpr ?_
  refine (Langlands.CategoryTheory.FunctorialCone.isIso_transportMap_iff (S.cone Λ) _ _).2 ?_
  exact (congrArg (fun H : FunctorialCone (chartSpecializationNatTrans Λ (ι := ι₀) f₀) =>
    IsIso (H.functor.map (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map
      (traitSpecializationQuotient Λ K h h₀)))) hS).mpr key

end Trait

end Langlands.Henniart.Laumon
