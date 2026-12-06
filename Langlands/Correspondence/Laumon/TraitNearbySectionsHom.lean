import Langlands.Correspondence.Laumon.SchemeSectionsHom
import Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso
import Langlands.Tactic.ExactOpaque

/-!
# The nearby stalk as morphisms on the geometric generic fibre

Let `M` be the nearby-cycles model of a chart `X^nr` over the strict trait, with geometric
generic fibre `j : 𝒳_η̄ ⟶ X^nr`, special fibre `i : X^nr_s ⟶ X^nr` and `ε = j`, and let
`P = Lε^* B^nr` for a complex `B` on `X`. A morphism `w : Lπ^*(Λ[-n]) ⟶ P` on `𝒳_η̄` gives the
morphism `Lπ^*(Λ[-n]) ⟶ Rj_* P` adjoint to it (`schemeSectionsLift`), and restricting along `i`
and a point `x` of the special fibre gives a morphism `Lπ^*(Λ[-n]) ⟶ Lx^* Ψ(B^nr)` into the stalk
of the nearby cycles (`genericToNearbyStalkHom`).

`genericToNearbyStalkHom_action` shows that this map intertwines the arithmetic actions: on the
geometric generic fibre, `σ` acts by `w ↦ (w restricted along g_σ) ≫ e_σ` with
`e_σ : Lg_σ^* P ⟶ P` the transport `traitNearbyGenericTransport`; on the stalk it acts by
`v ↦ (v restricted along Spec τ) ≫ t_σ` with `t_σ` the semilinear transport
`pointStalkSemilinearTransport` of `nearbyCyclesAction`, which is the form of the stalk action
under `pointSectionsHomEquiv` (`pointSectionsHomEquiv_pointStalkAction`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

/-- The component of a composite of whiskered transformations of the shape of
`NearbyCyclesModel.Hom.pullbackExchange`, followed by the image of a morphism under the composite
functor. -/
theorem whisker_comp_app_comp_map {A G S : Type*} [Category A] [Category G] [Category S]
    {Lε : A ⥤ G} {Rj : G ⥤ A} {Li : A ⥤ S} {Lt Lf : A ⥤ A} {Lg : G ⥤ G} {Lf' : S ⥤ S}
    (α : Li ⋙ Lf' ⟶ Lt ⋙ Li) (β : Rj ⋙ Lt ⟶ Lg ⋙ Rj) (γ : Lε ⋙ Lg ⟶ Lf ⋙ Lε) (E : A)
    (c : Lf.obj E ⟶ E) :
    (Functor.whiskerLeft (Lε ⋙ Rj) α ≫
        Functor.whiskerRight (Functor.whiskerLeft Lε β ≫ Functor.whiskerRight γ Rj) Li).app E ≫
      (Lε ⋙ Rj ⋙ Li).map c =
    α.app (Rj.obj (Lε.obj E)) ≫ Li.map (β.app (Lε.obj E) ≫ Rj.map (γ.app E ≫ Lε.map c)) := by
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_map, Functor.map_comp, Category.assoc]
  rfl

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

variable (B : DΛ[Λ, X])

/-- The arithmetic transport `Lg_σ^* P ⟶ P` of `P = Lε^* B^nr` on the geometric generic fibre:
the pullback comparison of the square `ε ∘ g_σ = s_σ ∘ ε` followed by `Lε^*` of the canonical
map `Ls_σ^* B^nr ⟶ B^nr` (from `s_σ` lying over `X`). -/
def traitNearbyGenericTransport (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    L(((traitNearbyModelGalois f σ hσ).generic)^*⟦Λ⟧).obj
        (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B) :=
  (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_ε).hom.app
      (strictChartPullback Λ ι f B) ≫
    L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).map
      ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)

/-- `nearbyCyclesAction` unfolded: the pullback comparison of the special fibres, then `Li^*` of
the base change morphism of the geometric generic fibres and of `Rj_*` of the generic
transport. -/
theorem nearbyCyclesAction_eq_exchange_comp (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    nearbyCyclesAction Λ f B σ hσ =
      (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app
          (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).obj
            (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B))) ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
          ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
              (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
              (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j).hom).app
              (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) ≫
            R(((traitNearbyModel ι f).j)_*⟦Λ⟧).map (traitNearbyGenericTransport Λ f B σ hσ)) := by
  delta nearbyCyclesAction NearbyCyclesModel.Hom.pullbackExchange NearbyCyclesModel.nearbyCycles
    traitNearbyGenericTransport
  have h := whisker_comp_app_comp_map
    (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
    (mateEquiv (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
      (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j).hom)
    (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_ε).hom
    (strictChartPullback Λ ι f B)
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

/-- The morphism `Lπ^*(Λ[-n]) ⟶ Ψ(B^nr) = Li^* Rj_* P` on the special fibre determined by a
morphism `w : Lπ^*(Λ[-n]) ⟶ P` on the geometric generic fibre: the morphism
`Lπ^*(Λ[-n]) ⟶ Rj_* P` adjoint to `w` (`schemeSectionsLift`), restricted along `i`. -/
def genericToNearbyHom (n : ℤ)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    schemeSectionsUnit Λ (strictChartSpecial ι f) n ⟶ chartNearbyCycles Λ ι f B :=
  schemeSectionsRestrict Λ (traitNearbyModel ι f).i n
    (schemeSectionsLift Λ (traitNearbyModel ι f).j n w)

/-- **Equivariance on the special fibre.** `genericToNearbyHom` carries the action
`w ↦ (w restricted along g_σ) ≫ e_σ` on the geometric generic fibre to the action
`v ↦ (v restricted along s_σ) ≫ nearbyCyclesAction σ` on the special fibre. -/
theorem genericToNearbyHom_action (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (n : ℤ)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyHom Λ f B n
        (schemeSectionsRestrict Λ (traitNearbyModelGalois f σ hσ).generic n w ≫
          traitNearbyGenericTransport Λ f B σ hσ) =
      schemeSectionsRestrict Λ (strictChartSpecialGalois f σ hσ) n (genericToNearbyHom Λ f B n w) ≫
        nearbyCyclesAction Λ f B σ hσ := by
  have h1 := congrArg (schemeSectionsRestrict Λ (traitNearbyModel ι f).i n)
    (schemeSectionsLift_action Λ (traitNearbyModelGalois f σ hσ).commSq_j n
      (traitNearbyGenericTransport Λ f B σ hσ) w)
  have h2 := schemeSectionsRestrict_action Λ (traitNearbyModel ι f).i
    (traitNearbyModelGalois f σ hσ).commSq_i n
    ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
        (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
        (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j).hom).app
        (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) ≫
      R(((traitNearbyModel ι f).j)_*⟦Λ⟧).map (traitNearbyGenericTransport Λ f B σ hσ))
    (schemeSectionsLift Λ (traitNearbyModel ι f).j n w)
  rw [nearbyCyclesAction_eq_exchange_comp]
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] (h1.trans h2)

/-- The morphism into the stalk of the nearby cycles at a point `x` of the special fibre: the
restriction along `x` of `genericToNearbyHom`. -/
def genericToNearbyStalkHom {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (n : ℤ)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    schemeSectionsUnit Λ (Spec (.of F)) n ⟶ L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B) :=
  schemeSectionsRestrict Λ x n (genericToNearbyHom Λ f B n w)

/-- **Equivariance on the stalk.** `genericToNearbyStalkHom` carries the action
`w ↦ (w restricted along g_σ) ≫ e_σ` on the geometric generic fibre to the action
`v ↦ (v restricted along Spec τ) ≫ t_σ` on the stalk, `t_σ` being the semilinear transport of
`nearbyCyclesAction`. -/
theorem genericToNearbyStalkHom_action {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) (n : ℤ)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyStalkHom Λ f B x n
        (schemeSectionsRestrict Λ (traitNearbyModelGalois f σ hσ).generic n w ≫
          traitNearbyGenericTransport Λ f B σ hσ) =
      schemeSectionsRestrict Λ (Spec.map (CommRingCat.ofHom τ)) n
          (genericToNearbyStalkHom Λ f B x n w) ≫
        pointStalkSemilinearTransport Λ (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x
          σ hσ τ hx := by
  rw [genericToNearbyStalkHom, genericToNearbyHom_action,
    schemeSectionsRestrict_action Λ x (CommSq.mk hx) n (nearbyCyclesAction Λ f B σ hσ)
      (genericToNearbyHom Λ f B n w),
    pointStalkSemilinearTransport_eq, genericToNearbyStalkHom]

/-- `genericToNearbyStalkHom` at `x` is bijective whenever restriction along the composite
`x ≫ i` into the total space is bijective on morphisms into `Rj_* P`: the adjoint step is
bijective, and restricting along `i` and then along `x` differs from restricting along `x ≫ i`
by the composition isomorphism. -/
theorem bijective_genericToNearbyStalkHom_of_restrict {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (h : Function.Bijective (schemeSectionsRestrict Λ (x ≫ (traitNearbyModel ι f).i) n
      (Q := R(((traitNearbyModel ι f).j)_*⟦Λ⟧).obj
        (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B))))) :
    Function.Bijective (genericToNearbyStalkHom Λ f B x n) := by
  have h' := (bijective_schemeSectionsRestrict_restrict Λ x (traitNearbyModel ι f).i n _ h).comp
    (bijective_schemeSectionsLift Λ (traitNearbyModel ι f).j n
      (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)))
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h'

section Identity

/-! ### Bijectivity on the identity chart of the end trait over a finite field -/

local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k

/-- Over a finite field, on the identity chart of the end trait, the map `genericToNearbyStalkHom`
at the rational closed point is bijective: derived coefficient sections invert the restriction
from the strict trait to its closed point
(`isIso_specZCoefficientSections_traitStrictClosedPoint_unit`). -/
theorem bijective_genericToNearbyStalkHom [Finite k] (B : DΛ[Λ, Spec (.of (endRing k))])
    (n : ℤ) : Function.Bijective (genericToNearbyStalkHom Λ f₀ B x₀ n) :=
  bijective_genericToNearbyStalkHom_of_restrict Λ f₀ B x₀ n
    (bijective_schemeSectionsRestrict Λ (x₀ ≫ (M₀).i) n _
      (isIso_specZCoefficientSections_traitStrictClosedPoint_unit Λ _))

end Identity

end Langlands.Henniart.Laumon
