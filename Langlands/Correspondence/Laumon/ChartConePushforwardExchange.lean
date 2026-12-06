import Langlands.CategoryTheory.TriangleExchangeRight
import Langlands.Correspondence.Laumon.ChartPullbackConeExchange
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AdjunctionShift
import Langlands.Tactic.ExactModProofsLenient
import Langlands.Tactic.ApplyUnchecked

/-!
# Pushforward exchange of cone triangles on strict charts

Transposing the pullback exchange of specialization cones gives a natural morphism
of triangles for the pushforward of a complex. The comparison is transported to
the chosen vanishing-cycles triangles.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

section Triangles

variable {C : Type*} [Category C] [HasShift C ℤ] {T₁ T₂ T₃ T₄ : Triangle C}
  (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃) (m : T₃ ⟶ T₄)

theorem triangle_comp₃_hom₁ {a₁ : T₁.obj₁ ⟶ T₂.obj₁} {m₁ : T₃.obj₁ ⟶ T₄.obj₁}
    (ha : a.hom₁ = a₁) (hm : m.hom₁ = m₁) : (a ≫ b ≫ m).hom₁ = a₁ ≫ b.hom₁ ≫ m₁ := by
  subst ha hm
  rfl

theorem triangle_comp₃_hom₂ {a₂ : T₁.obj₂ ⟶ T₂.obj₂} {m₂ : T₃.obj₂ ⟶ T₄.obj₂}
    (ha : a.hom₂ = a₂) (hm : m.hom₂ = m₂) : (a ≫ b ≫ m).hom₂ = a₂ ≫ b.hom₂ ≫ m₂ := by
  subst ha hm
  rfl

theorem triangle_comp₃_hom₃ {a₃ : T₁.obj₃ ⟶ T₂.obj₃} {m₃ : T₃.obj₃ ⟶ T₄.obj₃}
    (ha : a.hom₃ = a₃) (hm : m.hom₃ = m₃) : (a ≫ b ≫ m).hom₃ = a₃ ≫ b.hom₃ ≫ m₃ := by
  subst ha hm
  rfl

/-- The component at `K` of the mate of the forward map of an isomorphism `e`. Comparisons of
two such components whose data differ only up to definitional unfolding are made on the
arguments of this definition. -/
private def mateIsoApp {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁]
    [Category D₂] {G : C₁ ⥤ D₁} {H : C₂ ⥤ D₂} {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : D₁ ⥤ D₂}
    {R₂ : D₂ ⥤ D₁} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : G ⋙ L₂ ≅ L₁ ⋙ H) (K : C₂) :
    (R₁ ⋙ G).obj K ⟶ (H ⋙ R₂).obj K :=
  (mateEquiv adj₁ adj₂ e.hom).app K

/-- `mateEquiv_app_conj` for the forward map of an isomorphism `ε`, with the right-hand side
written by `mateIsoApp`. -/
private theorem mateIsoApp_conj {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂]
    [Category D₁] [Category D₂] {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {Ls : D₂ ⥤ D₁} {Rs : D₁ ⥤ D₂}
    (a : L ⊣ R) (b : Ls ⊣ Rs) {G₁ F₁ : C₁ ⥤ D₁} {G₂ F₂ : C₂ ⥤ D₂} (e₁ : G₁ ≅ F₁)
    (e₂ : G₂ ≅ F₂) (α : G₂ ⋙ Ls ⟶ L ⋙ G₁) (ε : F₂ ⋙ Ls ≅ L ⋙ F₁)
    (h : ∀ X, Ls.map (e₂.inv.app X) ≫ α.app X ≫ e₁.hom.app (L.obj X) = ε.hom.app X)
    (K : C₁) :
    e₂.inv.app (R.obj K) ≫ (mateEquiv a b α).app K ≫ Rs.map (e₁.hom.app K) =
      mateIsoApp a b ε K :=
  mateEquiv_app_conj a b e₁ e₂ α ε.hom h K

end Triangles

section Comparison

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

private def chosenToChartCone (K : 𝔻(strictChart ι f)) :
    chartVanishingTriangle Λ f K ≅ (chartConeTriangle Λ f).obj K :=
  (chartSpecializationCone Λ f h).comparison (chartVanishingTriangle_distinguished Λ f K) ≪≫
    FunctorialCone.ofTriangleFunctorTriangleIso (chartConeTriangle Λ f)
      (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
      (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K

private theorem chosenToChartCone_hom₁ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).hom.hom₁ = (chartConeTriangleπ₁Iso Λ f).inv.app K := by
  have e₁ := FunctorialCone.comparison_hom_hom₁ (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f K)
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_hom_hom₁ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₁ _ _).trans ?_
  rw [e₁, e₂]
  exact Category.id_comp _

private theorem chosenToChartCone_hom₂ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).hom.hom₂ = (chartConeTriangleπ₂Iso Λ f h).inv.app K := by
  have e₁ := FunctorialCone.comparison_hom_hom₂ (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f K)
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_hom_hom₂ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₂ _ _).trans ?_
  rw [e₁, e₂]
  exact Category.id_comp _

private theorem chosenToChartCone_inv₁ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).inv.hom₁ = (chartConeTriangleπ₁Iso Λ f).hom.app K := by
  have e₁ := FunctorialCone.comparison_inv_hom₁ (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f K)
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_inv_hom₁ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₁ _ _).trans ?_
  rw [e₂, e₁]
  exact Category.comp_id _

private theorem chosenToChartCone_inv₂ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).inv.hom₂ = (chartConeTriangleπ₂Iso Λ f h).hom.app K := by
  have e₁ := FunctorialCone.comparison_inv_hom₂ (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f K)
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_inv_hom₂ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₂ _ _).trans ?_
  rw [e₂, e₁]
  exact Category.comp_id _

private theorem chosenToChartCone_hom₃ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).hom.hom₃ =
      ((chartSpecializationCone Λ f h).thirdIso
        (chartVanishingTriangle_distinguished Λ f K)).hom := by
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_hom_hom₃ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₃ _ _).trans ?_
  rw [e₂]
  exact Category.comp_id _

private theorem chosenToChartCone_inv₃ (K : 𝔻(strictChart ι f)) :
    (chosenToChartCone Λ ι f h K).inv.hom₃ =
      ((chartSpecializationCone Λ f h).thirdIso
        (chartVanishingTriangle_distinguished Λ f K)).inv := by
  have e₂ := FunctorialCone.ofTriangleFunctorTriangleIso_inv_hom₃ (chartConeTriangle Λ f)
    (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartConeTriangle_distinguished Λ f) K
  refine (Pretriangulated.comp_hom₃ _ _).trans ?_
  rw [e₂]
  exact Category.id_comp _

end Comparison

section Exchange

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

local notation "M₁" => traitNearbyModel ι f₁
local notation "M₂" => traitNearbyModel ι f₂
local notation "φ" => traitNearbyModelMap ι v hv
local notation "c" => strictChartMap ι v hv
local notation "cₛ" => strictChartSpecialMap ι v hv
local notation "c_adj" => derivedUpperStarLowerStarAdjunction Λ c
local notation "cₛ_adj" => derivedUpperStarLowerStarAdjunction Λ cₛ

/-- The pullback exchange of the specialization cones for a map of strict charts. -/
def strictChartConePullbackExchange :
    chartConeTriangle Λ f₂ ⋙ L((cₛ)^*⟦Λ⟧).mapTriangle ⟶
      L((c)^*⟦Λ⟧) ⋙ chartConeTriangle Λ f₁ :=
  chartPullbackConeExchange Λ (φ).commSq_i (φ).commSq_j

private theorem traitNearbyModelMap_pullbackExchange_eq :
    (φ).pullbackExchange Λ =
      derivedUnitExchangeSnd
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (M₂).j))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (M₁).j))
        (pullbackSquareComparison Λ (φ).commSq_i).hom
        (pullbackSquareComparison Λ (φ).commSq_j) := by
  have e : pullbackSquareComparison Λ (φ).commSq_ε =
      (pullbackSquareComparison Λ (φ).commSq_j).symm :=
    pullbackSquareComparison_flip Λ (φ).commSq_j
  rw [NearbyCyclesModel.Hom.pullbackExchange, e]
  rfl

private theorem strictChartConePullbackExchange_hom₁ (K : 𝔻(strictChart ι f₂)) :
    L((cₛ)^*⟦Λ⟧).map ((chartConeTriangleπ₁Iso Λ f₂).inv.app K) ≫
      ((strictChartConePullbackExchange Λ ι v hv).app K).hom₁ ≫
        (chartConeTriangleπ₁Iso Λ f₁).hom.app (L((c)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ (φ).commSq_i).hom.app K :=
  chartPullbackConeExchange_hom₁ Λ (φ).commSq_i (φ).commSq_j K

private theorem strictChartConePullbackExchange_hom₂ (K : 𝔻(strictChart ι f₂)) :
    L((cₛ)^*⟦Λ⟧).map ((chartConeTriangleπ₂Iso Λ f₂ h).inv.app K) ≫
      ((strictChartConePullbackExchange Λ ι v hv).app K).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ f₁ h).hom.app (L((c)^*⟦Λ⟧).obj K) =
      ((φ).pullbackExchange Λ).app K := by
  have := weaklyEtale_traitNearbyModel_j h ι f₁
  have := weaklyEtale_traitNearbyModel_j h ι f₂
  rw [traitNearbyModelMap_pullbackExchange_eq]
  exact chartPullbackConeExchange_hom₂ Λ (φ).commSq_i (φ).commSq_j K

/-- The right mate of the pullback exchange, a natural map on specialization cones. -/
def strictChartConePushforwardExchange :
    R((c)_*⟦Λ⟧) ⋙ chartConeTriangle Λ f₂ ⟶ chartConeTriangle Λ f₁ ⋙ R((cₛ)_*⟦Λ⟧).mapTriangle :=
  triangleExchangeRight c_adj cₛ_adj (strictChartConePullbackExchange Λ ι v hv)

/-- The right mate on specialization cones transported to the chosen triangles. -/
def chosenChartPushforwardExchange (K : 𝔻(strictChart ι f₁)) :
    chartVanishingTriangle Λ f₂ (R((c)_*⟦Λ⟧).obj K) ⟶
      R((cₛ)_*⟦Λ⟧).mapTriangle.obj (chartVanishingTriangle Λ f₁ K) :=
  (chosenToChartCone Λ ι f₂ h (R((c)_*⟦Λ⟧).obj K)).hom ≫
    (strictChartConePushforwardExchange Λ ι v hv).app K ≫
    R((cₛ)_*⟦Λ⟧).mapTriangle.map (chosenToChartCone Λ ι f₁ h K).inv

/-- The third vertex of the chosen exchange is the third vertex of the right mate on
specialization cones, between the identifications of the chosen third vertices with the cones. -/
theorem chosenChartPushforwardExchange_hom₃ (K : 𝔻(strictChart ι f₁)) :
    (chosenChartPushforwardExchange Λ ι v hv h K).hom₃ =
      ((chartSpecializationCone Λ f₂ h).thirdIso
          (chartVanishingTriangle_distinguished Λ f₂ (R((c)_*⟦Λ⟧).obj K))).hom ≫
        ((strictChartConePushforwardExchange Λ ι v hv).app K).hom₃ ≫
        R((cₛ)_*⟦Λ⟧).map ((chartSpecializationCone Λ f₁ h).thirdIso
          (chartVanishingTriangle_distinguished Λ f₁ K)).inv :=
  triangle_comp₃_hom₃ _ _ _ (chosenToChartCone_hom₃ Λ ι f₂ h (R((c)_*⟦Λ⟧).obj K))
    ((Functor.mapTriangle_map_hom₃ _ _).trans
      (congrArg R((cₛ)_*⟦Λ⟧).map (chosenToChartCone_inv₃ Λ ι f₁ h K)))

private theorem chosenChartPushforwardExchange_hom₁ (K : 𝔻(strictChart ι f₁)) :
    (chosenChartPushforwardExchange Λ ι v hv h K).hom₁ =
      mateIsoApp c_adj cₛ_adj (pullbackSquareComparison Λ (X := (M₁).total)
        (Y := strictChart ι f₂) (p := c) (φ).commSq_i) K := by
  refine (triangle_comp₃_hom₁ _ _ _ (chosenToChartCone_hom₁ Λ ι f₂ h (R((c)_*⟦Λ⟧).obj K))
    ((Functor.mapTriangle_map_hom₁ _ _).trans
      (congrArg R((cₛ)_*⟦Λ⟧).map (chosenToChartCone_inv₁ Λ ι f₁ h K)))).trans ?_
  refine Eq.trans (congrArg (fun t =>
    (chartConeTriangleπ₁Iso Λ f₂).inv.app (R((c)_*⟦Λ⟧).obj K) ≫ t ≫
      R((cₛ)_*⟦Λ⟧).map ((chartConeTriangleπ₁Iso Λ f₁).hom.app K))
    (triangleExchangeRight_hom₁ c_adj cₛ_adj (strictChartConePullbackExchange Λ ι v hv) K)) ?_
  apply_unchecked mateIsoApp_conj with [a := c_adj, b := cₛ_adj,
    e₁ := chartConeTriangleπ₁Iso (ι := ι) Λ f₁, e₂ := chartConeTriangleπ₁Iso (ι := ι) Λ f₂,
    α := triangleSquareπ₁ (strictChartConePullbackExchange Λ ι v hv),
    ε := pullbackSquareComparison Λ (φ).commSq_i, K := K]
    using [strictChartConePullbackExchange_hom₁ Λ ι v hv]

/-- The component of the mate of the special-fibre comparison, unfolded. -/
private theorem mateIsoApp_commSq_i (K : 𝔻(strictChart ι f₁)) :
    @Eq (type_of% (chosenChartPushforwardExchange Λ ι v hv h K).hom₁)
      (mateIsoApp c_adj cₛ_adj (pullbackSquareComparison Λ (X := (M₁).total)
        (Y := strictChart ι f₂) (p := c) (φ).commSq_i) K)
      ((mateEquiv c_adj cₛ_adj (pullbackSquareComparison Λ (X := (M₁).total)
        (Y := strictChart ι f₂) (p := c) (φ).commSq_i).hom).app K) :=
  rfl

private theorem chosenChartPushforwardExchange_hom₁_eq (K : 𝔻(strictChart ι f₁)) :
    (chosenChartPushforwardExchange Λ ι v hv h K).hom₁ =
      (mateEquiv c_adj cₛ_adj (pullbackSquareComparison Λ (X := (M₁).total)
        (Y := strictChart ι f₂) (p := c) (φ).commSq_i).hom).app K :=
  (chosenChartPushforwardExchange_hom₁ Λ ι v hv h K).trans (mateIsoApp_commSq_i Λ ι v hv K)

private theorem chosenChartPushforwardExchange_hom₂ (K : 𝔻(strictChart ι f₁)) :
    (chosenChartPushforwardExchange Λ ι v hv h K).hom₂ =
      (mateEquiv c_adj cₛ_adj ((φ).pullbackExchange Λ)).app K := by
  refine (triangle_comp₃_hom₂ _ _ _ (chosenToChartCone_hom₂ Λ ι f₂ h (R((c)_*⟦Λ⟧).obj K))
    ((Functor.mapTriangle_map_hom₂ _ _).trans
      (congrArg R((cₛ)_*⟦Λ⟧).map (chosenToChartCone_inv₂ Λ ι f₁ h K)))).trans ?_
  refine Eq.trans (congrArg (fun t =>
    (chartConeTriangleπ₂Iso Λ f₂ h).inv.app (R((c)_*⟦Λ⟧).obj K) ≫ t ≫
      R((cₛ)_*⟦Λ⟧).map ((chartConeTriangleπ₂Iso Λ f₁ h).hom.app K))
    (triangleExchangeRight_hom₂ c_adj cₛ_adj (strictChartConePullbackExchange Λ ι v hv) K)) ?_
  exact mateEquiv_app_conj c_adj cₛ_adj (chartConeTriangleπ₂Iso Λ f₁ h)
    (chartConeTriangleπ₂Iso Λ f₂ h) (triangleSquareπ₂ (strictChartConePullbackExchange Λ ι v hv))
    ((φ).pullbackExchange Λ) (strictChartConePullbackExchange_hom₂ Λ ι v hv h) K

private theorem chosenChartPushforwardExchange_hom₂_eq (K : 𝔻(strictChart ι f₁)) :
    (chosenChartPushforwardExchange Λ ι v hv h K).hom₂ = ((φ).pushforwardExchange Λ).app K := by
  have l := chosenChartPushforwardExchange_hom₂ Λ ι v hv h K
  rw [NearbyCyclesModel.Hom.pushforwardExchange]
  exact_mod_proofs_lenient l

/-- The first two vertices of the chosen exchange are the special-fibre base change
and the pushforward exchange of nearby cycles. -/
theorem isVanishingCyclesProperExchange_chosenChartPushforwardExchange
    (K : 𝔻(strictChart ι f₁)) :
    IsVanishingCyclesProperExchange Λ φ (φ).commSq_i K
      (chosenChartPushforwardExchange Λ ι v hv h K) := by
  have l₁ := chosenChartPushforwardExchange_hom₁_eq Λ ι v hv h K
  have l₂ := chosenChartPushforwardExchange_hom₂_eq Λ ι v hv h K
  refine ⟨?_, ?_⟩
  · exact_mod_proofs_lenient l₁
  · exact_mod_proofs_lenient l₂

end Exchange

end Langlands.Henniart.Laumon
