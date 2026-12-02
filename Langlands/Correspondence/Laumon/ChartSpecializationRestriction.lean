import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.VanishingCycles
import WeilConjectures.SixFunctors.NearbyCycles.OpenExchange

/-!
# Restriction of chart specialization to open subcharts

For a morphism `u : X₁ ⟶ X₂` over `Spec A` and `ι : A →+* endStrictRing k`, the maps of strict
charts, special fibres and geometric generic fibres induced by `u`
(`strictChartMap`, `strictChartSpecialMap`, `traitNearbyGenericMap`) form Cartesian squares
as in `Langlands.Correspondence.Laumon.StrictChartFibreSquares`.

When `u` is an open immersion, nearby cycles commute with the restriction along it (the
pullback exchange of `WeilConjectures.SixFunctors.NearbyCycles.OpenExchange` is invertible), and
the specialization map is natural in the complex. Hence the vanishing cycles of a complex `B` on
`X₂` vanish on the open of the special fibre that is the special fibre of `X₁^nr` exactly when
the specialization map of the restriction of `B` to `X₁` is an isomorphism
(`isZero_upperStar_vanishingCycles_iff`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Squares

/-- The base change `X₁ ×_S T ⟶ X₂ ×_S T` of a morphism `m : X₁ ⟶ X₂` over `S` forms a
Cartesian square with the first projections. -/
theorem isPullback_pullbackMap_fst {X₁ X₂ S T : Scheme.{u}} {a₁ : X₁ ⟶ S} {a₂ : X₂ ⟶ S}
    (q : T ⟶ S) (m : X₁ ⟶ X₂) (hm : m ≫ a₂ = a₁) :
    IsPullback (pullback.map a₁ q a₂ q m (𝟙 T) (𝟙 S) (by rw [Category.comp_id, hm])
        (by rw [Category.comp_id, Category.id_comp]))
      (pullback.fst a₁ q) (pullback.fst a₂ q) m := by
  subst hm
  have s : IsPullback (pullback.map (m ≫ a₂) q a₂ q m (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]) ≫
          pullback.snd a₂ q)
      (pullback.fst (m ≫ a₂) q) q (m ≫ a₂) := by
    rw [pullback.lift_snd, Category.comp_id]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right s (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback a₂ q).flip

/-- The range of the top arrow of a Cartesian square over an open immersion is the preimage of
the range of the bottom arrow. -/
theorem opensRange_eq_preimage_of_isPullback {P₁ P₂ X₁ X₂ : Scheme.{u}} {g : P₁ ⟶ P₂}
    {p₁ : P₁ ⟶ X₁} {p₂ : P₂ ⟶ X₂} {m : X₁ ⟶ X₂} [IsOpenImmersion m] [IsOpenImmersion g]
    (h : IsPullback g p₁ p₂ m) :
    g.opensRange = p₂ ⁻¹ᵁ m.opensRange := by
  have e : g.opensRange = (h.isoPullback.hom ≫ pullback.fst p₂ m).opensRange :=
    TopologicalSpace.Opens.ext (by simp only [Scheme.Hom.coe_opensRange, h.isoPullback_hom_fst])
  rw [e, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]

end Squares

section OpenRestriction

/-- In a commutative square whose vertical arrows are isomorphisms, the top arrow is an
isomorphism exactly when the bottom arrow is. -/
theorem isIso_iff_of_comm_sq {C : Type*} [Category C] {X Y X' Y' : C} {a : X ⟶ Y}
    {b : X' ⟶ Y'} {e₁ : X ⟶ X'} {e₂ : Y ⟶ Y'} (h : a ≫ e₂ = e₁ ≫ b) (h₁ : IsIso e₁)
    (h₂ : IsIso e₂) : IsIso a ↔ IsIso b := by
  rw [← isIso_comp_right_iff a e₂, h, isIso_comp_left_iff]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The derived pullback along `e ≫ g` with `e` an isomorphism kills a complex exactly when
the derived pullback along `g` does. -/
theorem isZero_leftDerivedUpperStar_comp_iff {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (g : Y ⟶ Z)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    IsZero (L((e ≫ g)^*⟦Λ⟧).obj K) ↔ IsZero (L((g)^*⟦Λ⟧).obj K) := by
  refine ((leftDerivedUpperStarComp Λ e g).app K).isZero_iff.trans ⟨fun h ↦ ?_,
    fun h ↦ L((e)^*⟦Λ⟧).map_isZero h⟩
  have h' : IsZero (L((inv e ≫ e)^*⟦Λ⟧).obj (L((g)^*⟦Λ⟧).obj K)) :=
    ((leftDerivedUpperStarComp Λ (inv e) e).app _).isZero_iff.2 (L((inv e)^*⟦Λ⟧).map_isZero h)
  rw [IsIso.inv_hom_id] at h'
  exact ((leftDerivedUpperStarId Λ Y).app _).isZero_iff.1 h'

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}

/-- The derived pullback of the vanishing cycles of `K` along `g` is zero exactly when the
derived pullback of the specialization map of `K` along `g` is an isomorphism. -/
theorem isZero_upperStar_chartVanishingCycles_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    {T : Scheme.{u}} (g : T ⟶ strictChartSpecial ι f)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    IsZero (L((g)^*⟦Λ⟧).obj (chartVanishingCycles Λ f K)) ↔
      IsIso (L((g)^*⟦Λ⟧).map (chartSpecialization Λ f K)) :=
  Triangle.isZero₃_iff_isIso₁ _
    (L((g)^*⟦Λ⟧).map_distinguished _ (chosenCoconeTriangle_distinguished _))

/-- Whether the specialization map is an isomorphism depends only on the isomorphism class of
the complex. -/
theorem isIso_chartSpecialization_iff_of_iso {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (e : K ≅ K') :
    IsIso (chartSpecialization Λ f K) ↔ IsIso (chartSpecialization Λ f K') :=
  isIso_iff_of_comm_sq (chartSpecialization_naturality Λ f e.hom)
    (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).mapIso e).isIso_hom
    (((traitNearbyModel ι f).nearbyCycles Λ).mapIso e).isIso_hom

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁) [IsOpenImmersion u]

include hu in
variable (ι) in
instance isOpenImmersion_strictChartSpecialMap :
    IsOpenImmersion (strictChartSpecialMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_strictChartSpecialMap ι u hu) (isOpenImmersion_strictChartMap ι u hu)

/-- For an open immersion `u : X₁ ⟶ X₂` over `Spec A`, the restriction of the specialization
map of `K` on `X₂^nr` to the special fibre of `X₁^nr` is an isomorphism exactly when the
specialization map of the restriction of `K` to `X₁^nr` is one. -/
theorem isIso_map_chartSpecialization_iff
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₂))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f₂)))) :
    IsIso (L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map (chartSpecialization Λ f₂ K)) ↔
      IsIso (chartSpecialization Λ f₁ (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K)) := by
  have : IsOpenImmersion (traitNearbyModelMap ι u hu).total :=
    isOpenImmersion_strictChartMap ι u hu
  have := (traitNearbyModelMap ι u hu).isIso_pullbackExchange_of_isOpenImmersion Λ
    (isPullback_traitNearbyGenericMap ι u hu).flip
  exact isIso_iff_of_comm_sq (chartSpecialization_pullbackExchange Λ f₁ f₂
    (traitNearbyModelMap ι u hu) rfl (traitNearbyModelMap ι u hu).commSq_i K)
    (NatIso.isIso_app_of_isIso _ _) (NatIso.isIso_app_of_isIso _ _)

/-- Vanishing cycles commute with restriction to an open subchart: for an open immersion
`u : X₁ ⟶ X₂` over `Spec A` and an open `V` of the special fibre of `X₂^nr` which is the
special fibre of `X₁^nr`, the vanishing cycles of `B` vanish on `V` exactly when the
specialization map of the restriction of `B` to `X₁` is an isomorphism. -/
theorem isZero_upperStar_vanishingCycles_iff (V : (strictChartSpecial ι f₂).Opens)
    (hV : V = (strictChartSpecialMap ι u hu).opensRange)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂))) :
    IsZero (L((V.ι)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f₂ B)) ↔
      IsIso (nearbySpecialization Λ (ι := ι) f₁ (L((u)^*⟦Λ⟧).obj B)) := by
  subst hV
  rw [← isZero_leftDerivedUpperStar_comp_iff Λ (strictChartSpecialMap ι u hu).isoOpensRange.hom,
    Scheme.Hom.isoOpensRange_hom_ι, isZero_upperStar_chartVanishingCycles_iff,
    isIso_map_chartSpecialization_iff]
  exact isIso_chartSpecialization_iff_of_iso Λ f₁
    ((leftDerivedUpperStarComp Λ (strictChartMap ι u hu) (strictChartProjection ι f₂)).symm.app B ≪≫
      eqToIso (congrArg (fun g ↦ L((g)^*⟦Λ⟧).obj B) (strictChartMap_projection ι u hu)) ≪≫
      (leftDerivedUpperStarComp Λ (strictChartProjection ι f₁) u).app B)

end OpenRestriction

end Langlands.Henniart.Laumon
