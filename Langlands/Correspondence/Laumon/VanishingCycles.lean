import Langlands.Correspondence.Laumon.NearbyGenericFibre
import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import WeilConjectures.SixFunctors.NearbyCycles.ProperExchangeFinite
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsTriangulated

/-!
# Vanishing cycles on the strict charts

The vanishing cycles `Φ(K)` of a complex `K` on a strict chart are the third vertex of a chosen
distinguished triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` on the specialization map. The
statements give its long exact sequence, a compatible system of maps on the chosen `Φ` (maps of
inputs, the arithmetic action, coefficient changes and the generic-fibre exchange), and the
comparisons of the triangles under proper direct image, pointed local restriction and change of
trait.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Cone

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A chosen distinguished triangle `X ⟶ Y ⟶ Z ⟶ X[1]` on a morphism `u : X ⟶ Y`. -/
def chosenCoconeTriangle {X Y : C} (u : X ⟶ Y) : Triangle C :=
  Triangle.mk u (Classical.choose (Classical.choose_spec (distinguished_cocone_triangle u)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec
      (distinguished_cocone_triangle u))))

theorem chosenCoconeTriangle_distinguished {X Y : C} (u : X ⟶ Y) :
    chosenCoconeTriangle u ∈ distTriang C :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (distinguished_cocone_triangle u)))

end Cone

variable {k : Type u} [Field k]

/-- The derived extension of scalars along a coefficient change commutes with the shifts. It is
`Mod.commShift_leftDerivedExtendScalars`, for the symmetric structure
`proEtSheafSymmetricCategory Y`. -/
instance commShift_leftDerivedExtendScalars_coefficientMap
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (Y : Scheme.{u}) :
    (L(Mod.extendScalars (coefficientMap a Y))).CommShift ℤ :=
  letI := proEtSheafSymmetricCategory Y
  Mod.commShift_leftDerivedExtendScalars (coefficientMap a Y)

section Defs

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The vanishing-cycles triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` of a complex `K` on `X^nr`:
the chosen distinguished triangle on `chartSpecialization Λ f K`. -/
def chartVanishingTriangle
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    Triangle (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))) :=
  chosenCoconeTriangle (chartSpecialization Λ f K)

/-- The vanishing cycles `Φ(K)` of a complex `K` on `X^nr`. -/
abbrev chartVanishingCycles
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :=
  (chartVanishingTriangle Λ f K).obj₃

/-- The vanishing cycles `Φ(B) = Φ(B^nr)` of a complex `B` on `X`. -/
abbrev vanishingCycles
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :=
  chartVanishingCycles Λ f (strictChartPullback Λ ι f B)

/-- The vanishing-cycles triangle of the model with geometric generic field `Ω_a`. -/
def algebraicChartVanishingTriangle
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    Triangle (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))) :=
  chosenCoconeTriangle (algebraicChartSpecialization Λ f K)

/-- The vanishing cycles `Φ_a(K)` of the model with geometric generic field `Ω_a`. -/
abbrev algebraicChartVanishingCycles
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :=
  (algebraicChartVanishingTriangle Λ f K).obj₃

/-- The action of `σ` on `Li^* B^nr`: the pullback comparison of the special-fibre square of the
model automorphism, then the identification of the pullback of `B^nr` along `strictChartGalois`
with `B^nr`. -/
def specialFibreAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) ⟶
      L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B) :=
  (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app _ ≫
    L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
      ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)

/-- Specialization `Ls^* Lp^* B^nr ⟶ Ls^* Ra_* La^*Lp^* B^nr` on the strict localization at a
geometric point `x` of the special fibre: the stalk at its closed point `s` of the unit of
`La^* ⊣ Ra_*` for the inclusion `a` of its generic fibre, where `p` is the map of the strict
localization to `X^nr`. -/
def strictLocalSpecialization {F : Type u} [Field F] [IsSepClosed F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L((strictLocalClosedPoint x)^*⟦Λ⟧).obj
        (L((Scheme.strictLocalizationToBase (strictChartPoint ι f x))^*⟦Λ⟧).obj
          (strictChartPullback Λ ι f B)) ⟶
      strictLocalNearbyGerm Λ x B :=
  L((strictLocalClosedPoint x)^*⟦Λ⟧).map
    ((derivedUpperStarLowerStarAdjunction Λ (strictLocalGenericInclusion x)).unit.app _ ≫
      R((strictLocalGenericInclusion x)_*⟦Λ⟧).map
        ((leftDerivedUpperStarComp Λ (strictLocalGenericInclusion x)
          (Scheme.strictLocalizationToBase (strictChartPoint ι f x))).inv.app
            (strictChartPullback Λ ι f B)))

/-- The identification `Lx^* Li^* K ≅ Ls^* Lp^* K` of the stalks at `x` and at the closed point of
the strict localization. -/
def strictLocalStalkIso {F : Type u} [Field F] [IsSepClosed F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    L((x)^*⟦Λ⟧).obj (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj K) ≅
      L((strictLocalClosedPoint x)^*⟦Λ⟧).obj
        (L((Scheme.strictLocalizationToBase (strictChartPoint ι f x))^*⟦Λ⟧).obj K) :=
  (leftDerivedUpperStarComp Λ x (traitNearbyModel ι f).i).symm.app K ≪≫
    (leftDerivedUpperStarCompOfEq Λ
      (Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationToBase
        (strictChartPoint ι f x))).app K

/-- The model with total space and source `Z`, geometric generic fibre `G`, special fibre `Z'`
and `ε = j`. -/
def selfNearbyModel {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z) : NearbyCyclesModel Z Z' :=
  ⟨Z, G, j, i, j⟩

/-- Specialization `Li^* K ⟶ Ψ K` on `selfNearbyModel j i`, using `ε = j ≫ id`. -/
def selfModelSpecialization {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    L((i)^*⟦Λ⟧).obj K ⟶ ((selfNearbyModel j i).nearbyCycles Λ).obj K :=
  (selfNearbyModel j i).twistSpecializationMap Λ
    ((leftDerivedUpperStarCompOfEq Λ (Category.comp_id j)).app K ≪≫
      L((j)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarId Λ Z).app K))

/-- `Li^* Lp^* Λ ≅ Λ` for the tensor unit `Λ` on `X`: the unit isomorphisms of the pullbacks
along `p` and `i`. -/
def specialFibreUnitIso :
    L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι f (𝟙_ _)) ≅ 𝟙_ _ :=
  (L(((traitNearbyModel ι f).i)^*⟦Λ⟧)).mapIso
      (leftDerivedUpperStarUnitIso Λ (strictChartProjection ι f)) ≪≫
    leftDerivedUpperStarUnitIso Λ (traitNearbyModel ι f).i

end Defs

/-- A family `φ_σ : L(s_σ)^* Φ(B) ⟶ Φ(B)` is an action on the vanishing cycles of `B` compatible
with the triangle: each `φ_σ` is the third component of a morphism from the pullback of the
vanishing-cycles triangle to itself whose first two components are `specialFibreAction` and
`nearbyCyclesAction`, and the family satisfies the unit and composition laws of
`nearbyCyclesAction`. -/
def IsVanishingCyclesAction (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (φ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶
        vanishingCycles Λ f B) : Prop :=
  (∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
      chartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧ θ.hom₂ = nearbyCyclesAction Λ f B σ hσ ∧
        θ.hom₃ = φ σ hσ) ∧
  (∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι,
    ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
      φ 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj (vanishingCycles Λ f B)) e) ≫
        (leftDerivedUpperStarId Λ _).hom.app _) ∧
  ∀ (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι),
    ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
        strictChartSpecialGalois f (σ * σ') hσσ',
      φ (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (φ σ' hσ') ≫ φ σ hσ

section System

/-- Maps on the chosen vanishing cycles of a chart, for all coefficient rings at once: maps
`Φ(g)` for the morphisms `g` of complexes on `X^nr`, maps `φ_σ : L(s_σ)^* Φ(B) ⟶ Φ(B)` for the
complexes `B` on `X`, coefficient comparisons `T_a Φ(K) ⟶ Φ(T_a K)` and generic-fibre
comparisons `Φ(K) ⟶ Φ_a(K)`. The structure holds the maps only; `VanishingCyclesMaps.IsSystem`
states their compatibility. -/
structure VanishingCyclesMaps {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) where
  /-- The map `Φ(g) : Φ(K) ⟶ Φ(K')` of a morphism `g : K ⟶ K'` of complexes on `X^nr`. -/
  map : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))},
    (K ⟶ K') → (chartVanishingCycles Λ f K ⟶ chartVanishingCycles Λ f K')
  /-- The action `φ_σ : L(s_σ)^* Φ(B) ⟶ Φ(B)` on the vanishing cycles of a complex `B` on `X`. -/
  act : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
          (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶ vanishingCycles Λ f B
  /-- The coefficient comparison `T_a Φ(K) ⟶ Φ(T_a K)` of a coefficient change `a : Λ ⟶ Λ'`. -/
  coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).obj
        (chartVanishingCycles Λ f K) ⟶
      chartVanishingCycles Λ' f ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)
  /-- The generic-fibre comparison `Φ(K) ⟶ Φ_a(K)`. -/
  generic : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    chartVanishingCycles Λ f K ⟶ algebraicChartVanishingCycles Λ f K

namespace VanishingCyclesMaps

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} (S : VanishingCyclesMaps ι f)

/-- The maps `Φ(g)` are functorial and compatible with the triangles: `Φ(g)` is the third
component of a morphism of vanishing-cycles triangles over `Li^* g` and `Ψ(g)`, and `Φ` preserves
identities and composition. -/
def IsFunctorial : Prop :=
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    ∃ θ : chartVanishingTriangle Λ f K ⟶ chartVanishingTriangle Λ f K',
      θ.hom₁ = L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((traitNearbyModel ι f).nearbyCycles Λ).map g ∧ θ.hom₃ = S.map Λ g) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))), S.map Λ (𝟙 K) = 𝟙 _) ∧
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {K K' K'' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') (h : K' ⟶ K''),
    S.map Λ (g ≫ h) = S.map Λ g ≫ S.map Λ h

/-- The maps `φ_σ` are an arithmetic action: for every `B` they satisfy
`IsVanishingCyclesAction`, and they are natural in `B`. -/
def IsEquivariant : Prop :=
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))),
    IsVanishingCyclesAction Λ f B (S.act Λ B)) ∧
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {B B' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))} (g : B ⟶ B')
          (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (S.map Λ (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫ S.act Λ B' σ hσ =
      S.act Λ B σ hσ ≫ S.map Λ (L((strictChartProjection ι f)^*⟦Λ⟧).map g)

/-- The coefficient comparisons are compatible with the triangles, the maps `Φ(g)` and the
action. In order: the comparison is the third component of a morphism of triangles over the
pullback isomorphism and the coefficient comparison of nearby cycles; it is invertible when that
of `Ψ` is; it is natural in `K`; it intertwines the actions on `Φ(B)` and `Φ(T_a B)`; it is
transitive for composite coefficient changes. -/
def IsCoefficientCompatible : Prop :=
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
        (chartVanishingTriangle Λ f K) ⟶ chartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj
            K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = chartNearbyCyclesCoefficientMap f a K ∧ θ.hom₃ = S.coeff a K) ∧
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    IsIso (chartNearbyCyclesCoefficientMap f a K) → IsIso (S.coeff a K)) ∧
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.map Λ g) ≫ S.coeff a
        K' =
      S.coeff a K ≫ S.map Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map g)) ∧
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
        (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.act Λ B σ hσ) ≫
        S.coeff a (strictChartPullback Λ ι f B) ≫ S.map Λ'
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
          (vanishingCycles Λ f B) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map
          (S.coeff a (strictChartPullback Λ ι f B) ≫
            S.map Λ' ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)) ≫
        S.act Λ' ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ) ∧
  ∀ {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
    (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
    (hc : a ≫ b = c) (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    S.coeff c K ≫ S.map Λ'' ((coefficientChangeCompIso a b c hc (strictChart ι f)).hom.app K) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          (chartVanishingCycles Λ f K) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map (S.coeff a K) ≫
        S.coeff b ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)

/-- The generic-fibre comparisons are compatible with the triangles, the maps `Φ(g)`, the action
and the coefficient comparisons. In order: the comparison is the third component of a morphism
of triangles over the identity and the generic-fibre comparison of nearby cycles; it is
invertible; it carries `Φ(g)` to a map `Φ_a(K) ⟶ Φ_a(K')` over `Li^* g` and `Ψ_a(g)`; it carries
`φ_σ` to a map on `Φ_a(B)` over `specialFibreAction` and `algebraicNearbyCyclesAction`, for every
lift `τ` of `σ` to `Ω_a`; it carries the coefficient comparison of `Φ` to one of `Φ_a` over the
pullback isomorphism and the coefficient comparison of `Ψ_a`. -/
def IsGenericCompatible : Prop :=
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
      θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧ θ.hom₃ = S.generic Λ K) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))), IsIso (S.generic Λ K)) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    ∃ θ : algebraicChartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K',
      θ.hom₁ = L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g ∧
        S.map Λ g ≫ S.generic Λ K' = S.generic Λ K ≫ θ.hom₃) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
          (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom),
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = algebraicNearbyCyclesAction Λ f B σ hσ τ hτ ∧
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (S.generic Λ (strictChartPullback Λ ι f B)) ≫ θ.hom₃ =
          S.act Λ B σ hσ ≫ S.generic Λ (strictChartPullback Λ ι f B)) ∧
  ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f K) ⟶
        algebraicChartVanishingTriangle Λ' f ((L(Mod.extendScalars
            (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = (algebraicTraitNearbyModel ι f).extendScalarsComparison a K ∧
        (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.generic Λ K) ≫
            θ.hom₃ =
          S.coeff a K ≫ S.generic Λ' ((L(Mod.extendScalars
              (coefficientMap a (strictChart ι f)))).obj K)

/-- The maps form a compatible system on the chosen vanishing cycles: functoriality, the
arithmetic action, and the coefficient and generic-fibre comparisons with their naturality and
equivariance. -/
def IsSystem : Prop :=
  S.IsFunctorial ∧ S.IsEquivariant ∧ S.IsCoefficientCompatible ∧ S.IsGenericCompatible

end VanishingCyclesMaps

end System

/-- The vanishing-cycles triangle is distinguished and has its long exact sequence of cohomology,
and the chosen vanishing cycles of a chart carry a compatible system of maps: functoriality in
the complex, the arithmetic action, and the coefficient and generic-fibre comparisons, with
their naturality and equivariance (`VanishingCyclesMaps.IsSystem`). -/
def VanishingCyclesTriangleStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
          Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))),
      chartVanishingTriangle Λ f K ∈ distTriang _ ∧
      ∀ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁),
        (∀ w, (ShortComplex.mk
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₁)
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₂)
          w).Exact) ∧
        (∀ w, (ShortComplex.mk
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₂)
          ((DerivedCategory.homologyFunctor _ 0).homologySequenceδ (chartVanishingTriangle Λ f K)
            n₀ n₁ h) w).Exact) ∧
        (∀ w, (ShortComplex.mk
          ((DerivedCategory.homologyFunctor _ 0).homologySequenceδ (chartVanishingTriangle Λ f K)
            n₀ n₁ h)
          (((DerivedCategory.homologyFunctor _ 0).shift n₁).map (chartVanishingTriangle Λ f K).mor₁)
          w).Exact)) ∧
    ∃ S : VanishingCyclesMaps ι f, S.IsSystem

section ProperExchange

variable {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing k}
  {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

/-- A morphism `θ` from the vanishing-cycles triangle of `Ra_* K` to `Ra'_*` of the
vanishing-cycles triangle of `K` is a proper exchange of triangles: its first component is the
base change map of the special-fibre square `sq` and its second component is the pushforward
exchange of nearby cycles of `φ`. -/
def IsVanishingCyclesProperExchange (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ]
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a')
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K)) : Prop :=
  θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
    θ.hom₂ = (φ.pushforwardExchange Λ).app K

/-- Maps `t : Φ₂(Ra_* K) ⟶ Ra'_* Φ₁(K)` with coefficients `Λ` and
`t' : Φ₂(Ra_* T_α K) ⟶ Ra'_* Φ₁(T_α K)` with coefficients `Λ'` correspond under the coefficient
change `α : Λ ⟶ Λ'`, for the coefficient comparisons of the maps `S₁` and `S₂` on the two charts:
`T_α(t)`, then the pushforward comparison of `a'` at `Φ₁(K)` and `Ra'_*` of the coefficient
comparison of `S₁`, equals the coefficient comparison of `S₂`, then `Φ₂` of the pushforward
comparison of `a` at `K`, then `t'`. -/
def IsProperExchangeCoefficientCompatible
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (α : Λ ⟶ Λ') [IsMonHom α]
    (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂)
    (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (t : chartVanishingCycles Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      R((a')_*⟦Λ⟧).obj (chartVanishingCycles Λ f₁ K))
    (t' : chartVanishingCycles Λ' f₂ (R((a)_*⟦Λ'⟧).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
      R((a')_*⟦Λ'⟧).obj (chartVanishingCycles Λ' f₁
        ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))) : Prop :=
  (L(Mod.extendScalars (coefficientMap α (strictChartSpecial ι₂ f₂)))).map t ≫
      (derivedUpperStarExtendScalarsPushHom α a').app (chartVanishingCycles Λ f₁ K) ≫
      R((a')_*⟦Λ'⟧).map (S₁.coeff α K) =
    S₂.coeff α (R((a)_*⟦Λ⟧).obj K) ≫
      S₂.map Λ' ((derivedUpperStarExtendScalarsPushHom α a).app K) ≫ t'

end ProperExchange

/-- Proper exchange (SGA 7 XIII (2.1.7.1)) and pointed local restriction for the
vanishing-cycles triangles, and the compatibility of the proper exchange with changes of
coefficients: the two prescribed components (the base change map and the pushforward exchange of
nearby cycles) commute with the coefficient comparisons, and every proper exchange of triangles
with coefficients `Λ` has a proper exchange with coefficients `Λ'` whose third component
corresponds to its own under the coefficient comparisons of vanishing cycles, when the
comparisons at the triangle of `Ra_* K` are invertible. -/
def VanishingCyclesProperExchangeStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (k : Type u) [Field k],
    (∀ (A₁ A₂ : Type u) [CommRing A₁] [CommRing A₂] (ι₁ : A₁ →+* endStrictRing k)
        (ι₂ : A₂ →+* endStrictRing k) (X₁ X₂ : Scheme.{u}) (f₁ : X₁ ⟶ Spec (.of A₁))
        (f₂ : X₂ ⟶ Spec (.of A₂)) (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
        (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
        (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (_ : φ.total = a)
        (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
          (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))),
      ∃ θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
          (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K),
        θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
            (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
          θ.hom₂ = (φ.pushforwardExchange Λ).app K ∧
          (IsIso θ.hom₁ → IsIso θ.hom₂ → IsIso θ.hom₃)) ∧
    (∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X : Scheme.{u})
      (f : X ⟶ Spec (.of A))
      (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)))
      (F : Type u) [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f),
      ∃ θ : (L((x)^*⟦Λ⟧)).mapTriangle.obj
          (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        chosenCoconeTriangle (strictLocalSpecialization Λ f x B),
        θ.hom₁ = (strictLocalStalkIso Λ f x (strictChartPullback Λ ι f B)).hom ∧
          θ.hom₂ = strictNearbyStalkRestriction Λ x B ∧
          (IsIso (strictNearbyStalkRestriction Λ x B) → IsIso θ.hom₃)) ∧
    (∀ (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
      (α : Λ ⟶ Λ') [IsMonHom α]
      (A₁ A₂ : Type u) [CommRing A₁] [CommRing A₂] (ι₁ : A₁ →+* endStrictRing k)
      (ι₂ : A₂ →+* endStrictRing k) (X₁ X₂ : Scheme.{u}) (f₁ : X₁ ⟶ Spec (.of A₁))
      (f₂ : X₂ ⟶ Spec (.of A₂)) (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
      (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
      (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (_ : φ.total = a)
      (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
      (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
        (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁)))),
      (L(Mod.extendScalars (coefficientMap α (strictChartSpecial ι₂ f₂)))).map
            ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
              (derivedUpperStarLowerStarAdjunction Λ a')
              (pullbackSquareComparison Λ sq).hom).app K) ≫
          (derivedUpperStarExtendScalarsPushHom α a').app
            (L(((traitNearbyModel ι₁ f₁).i)^*⟦Λ⟧).obj K) ≫
          R((a')_*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₁ f₁).i).hom.app K) =
        (derivedUpperStarExtendScalarsIso α (traitNearbyModel ι₂ f₂).i).hom.app
            (R((a)_*⟦Λ⟧).obj K) ≫
          L(((traitNearbyModel ι₂ f₂).i)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsPushHom α a).app K) ≫
          (mateEquiv (derivedUpperStarLowerStarAdjunction Λ' a)
            (derivedUpperStarLowerStarAdjunction Λ' a')
            (pullbackSquareComparison Λ' sq).hom).app
              ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) ∧
      (L(Mod.extendScalars (coefficientMap α (strictChartSpecial ι₂ f₂)))).map
            ((φ.pushforwardExchange Λ).app K) ≫
          (derivedUpperStarExtendScalarsPushHom α a').app
            (((traitNearbyModel ι₁ f₁).nearbyCycles Λ).obj K) ≫
          R((a')_*⟦Λ'⟧).map (chartNearbyCyclesCoefficientMap f₁ α K) =
        chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K) ≫
          ((traitNearbyModel ι₂ f₂).nearbyCycles Λ').map
            ((derivedUpperStarExtendScalarsPushHom α a).app K) ≫
          (φ.pushforwardExchange Λ').app
            ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ∧
    ∀ (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
      (α : Λ ⟶ Λ') [IsMonHom α]
      (A₁ A₂ : Type u) [CommRing A₁] [CommRing A₂] (ι₁ : A₁ →+* endStrictRing k)
      (ι₂ : A₂ →+* endStrictRing k) (X₁ X₂ : Scheme.{u}) (f₁ : X₁ ⟶ Spec (.of A₁))
      (f₂ : X₂ ⟶ Spec (.of A₂)) (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
      (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
      (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (_ : φ.total = a)
      (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
      (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂),
      S₁.IsSystem → S₂.IsSystem →
      ∀ (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
          (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
        (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
          (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K)),
        IsVanishingCyclesProperExchange Λ φ sq K θ →
        IsIso ((derivedUpperStarExtendScalarsPushHom α a).app K) →
        IsIso (chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K)) →
        ∃ θ' : chartVanishingTriangle Λ' f₂ (R((a)_*⟦Λ'⟧).obj
              ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
            (R((a')_*⟦Λ'⟧)).mapTriangle.obj (chartVanishingTriangle Λ' f₁
              ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)),
          IsVanishingCyclesProperExchange Λ' φ sq
              ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) θ' ∧
            IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃

/-- Proper exchange of vanishing cycles with finite coefficients: for a proper morphism of charts
over the strict target with cartesian special and generic squares, the comparison of the
vanishing-cycles triangles is invertible at bounded below complexes of étale origin. -/
def VanishingCyclesFiniteProperExchangeStatement : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (k : Type u) [Field k] (A₁ A₂ : Type u) [CommRing A₁] [CommRing A₂]
    (ι₁ : A₁ →+* endStrictRing k) (ι₂ : A₂ →+* endStrictRing k) (X₁ X₂ : Scheme.{u})
    (f₁ : X₁ ⟶ Spec (.of A₁)) (f₂ : X₂ ⟶ Spec (.of A₂)) (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    [IsProper a] (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (_ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (_ : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι₁ f₁)))),
    DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
        ((finiteCoefficientDerivedEquivalence _ T).functor.obj K) →
      ∃ θ : chartVanishingTriangle (Profinite.continuousMapRingObj T) f₂
            (R((a)_*⟦Profinite.continuousMapRingObj T⟧).obj K) ⟶
          (R((a')_*⟦Profinite.continuousMapRingObj T⟧)).mapTriangle.obj
            (chartVanishingTriangle (Profinite.continuousMapRingObj T) f₁ K),
        θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
            a) (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) a')
            (pullbackSquareComparison (Profinite.continuousMapRingObj T) hi.toCommSq).hom).app K ∧
          θ.hom₂ = (φ.pushforwardExchange (Profinite.continuousMapRingObj T)).app K ∧
          IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃

/-- Proper exchange of vanishing cycles with integral and rational `ℓ`-adic coefficients: for a
proper morphism of strict charts of finite type over the strict target, with cartesian special
and generic squares, the comparison of the vanishing-cycles triangles is invertible at derived
complete bounded constructible `𝒪_L`-complexes and at bounded constructible `ℚ̄_ℓ`-complexes.
Every proper exchange of triangles of such an `𝒪_L`-complex `K` has, for the coefficient
comparisons of any two systems of maps on the charts, corresponding proper exchanges of triangles
at the reductions of `K` modulo `ℓⁿ`, at `L ⊗ K` and at `ℚ̄_ℓ ⊗ K`. -/
def VanishingCyclesAdicProperExchangeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsDiscreteValuationRing (endStrictRing k)],
    ringChar k ≠ ℓ →
    ∀ (A₁ A₂ : Type u) [CommRing A₁] [CommRing A₂]
    (ι₁ : A₁ →+* endStrictRing k) (ι₂ : A₂ →+* endStrictRing k) (X₁ X₂ : Scheme.{u})
    (f₁ : X₁ ⟶ Spec (.of A₁)) (f₂ : X₂ ⟶ Spec (.of A₂))
    [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
    [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
    (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    [IsProper a] (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (_ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (_ : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε),
    (∀ (L : PadicAlgCl.FiniteIntermediateField ℓ)
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
          (strictChart ι₁ f₁)) Ab.{u + 1})
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁)))),
      derivedCompleteIntegers ℓ L (strictChart ι₁ f₁) K →
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
          (strictChart ι₁ f₁)) K →
      ∃ θ : chartVanishingTriangle (Profinite.padicIntegersRingObj ℓ L.1) f₂
          (R((a)_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧).obj K) ⟶
          (R((a')_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).mapTriangle.obj (chartVanishingTriangle
              (Profinite.padicIntegersRingObj ℓ L.1) f₁ K),
        θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction
            (Profinite.padicIntegersRingObj ℓ L.1) a)
            (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ L.1) a')
            (pullbackSquareComparison (Profinite.padicIntegersRingObj ℓ L.1) hi.toCommSq).hom).app K
                ∧
          θ.hom₂ = (φ.pushforwardExchange (Profinite.padicIntegersRingObj ℓ L.1)).app K ∧
          IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃) ∧
    (∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
        (strictChart ι₁ f₁)) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁))),
      boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁)) K
          →
      ∃ θ : chartVanishingTriangle (Profinite.padicAlgClRingObj ℓ) f₂
          (R((a)_*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K) ⟶
          (R((a')_*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapTriangle.obj (chartVanishingTriangle
              (Profinite.padicAlgClRingObj ℓ) f₁ K),
        θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a)
            (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a')
            (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).hom).app K ∧
          θ.hom₂ = (φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K ∧
          IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃) ∧
    ∀ (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂),
      S₁.IsSystem → S₂.IsSystem →
      ∀ (L : PadicAlgCl.FiniteIntermediateField ℓ)
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
          (strictChart ι₁ f₁)) Ab.{u + 1})
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁)))),
      derivedCompleteIntegers ℓ L (strictChart ι₁ f₁) K →
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
          (strictChart ι₁ f₁)) K →
      ∀ θ : chartVanishingTriangle (Profinite.padicIntegersRingObj ℓ L.1) f₂
          (R((a)_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧).obj K) ⟶
          (R((a')_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).mapTriangle.obj (chartVanishingTriangle
              (Profinite.padicIntegersRingObj ℓ L.1) f₁ K),
        IsVanishingCyclesProperExchange (Profinite.padicIntegersRingObj ℓ L.1) φ hi.toCommSq K θ →
        (∀ n : ℕ, ∃ θₙ : chartVanishingTriangle (Profinite.integersModPowRingObj ℓ L.1 n) f₂
              (R((a)_*⟦Profinite.integersModPowRingObj ℓ L.1 n⟧).obj
                ((L(Mod.extendScalars (coefficientMap
                  (Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n)
                  (strictChart ι₁ f₁)))).obj K)) ⟶
            (R((a')_*⟦Profinite.integersModPowRingObj ℓ L.1 n⟧)).mapTriangle.obj
              (chartVanishingTriangle (Profinite.integersModPowRingObj ℓ L.1 n) f₁
                ((L(Mod.extendScalars (coefficientMap
                  (Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n)
                  (strictChart ι₁ f₁)))).obj K)),
          IsVanishingCyclesProperExchange (Profinite.integersModPowRingObj ℓ L.1 n) φ
              hi.toCommSq _ θₙ ∧
            IsProperExchangeCoefficientCompatible
              (Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n) S₁ S₂ a a' K
              θ.hom₃ θₙ.hom₃) ∧
        ∃ θL : chartVanishingTriangle (Profinite.continuousMapRingObj L.1) f₂
              (R((a)_*⟦Profinite.continuousMapRingObj L.1⟧).obj
                ((L(Mod.extendScalars (coefficientMap
                  (padicIntegersRingObjToContinuousMapRingObj ℓ L)
                  (strictChart ι₁ f₁)))).obj K)) ⟶
            (R((a')_*⟦Profinite.continuousMapRingObj L.1⟧)).mapTriangle.obj
              (chartVanishingTriangle (Profinite.continuousMapRingObj L.1) f₁
                ((L(Mod.extendScalars (coefficientMap
                  (padicIntegersRingObjToContinuousMapRingObj ℓ L)
                  (strictChart ι₁ f₁)))).obj K)),
          IsVanishingCyclesProperExchange (Profinite.continuousMapRingObj L.1) φ hi.toCommSq _ θL ∧
            IsProperExchangeCoefficientCompatible
              (padicIntegersRingObjToContinuousMapRingObj ℓ L) S₁ S₂ a a' K θ.hom₃ θL.hom₃ ∧
            ∃ θE : chartVanishingTriangle (Profinite.padicAlgClRingObj ℓ) f₂
                  (R((a)_*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
                    ((ladicRationalization ℓ L (strictChart ι₁ f₁)).obj K)) ⟶
                (R((a')_*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapTriangle.obj
                  (chartVanishingTriangle (Profinite.padicAlgClRingObj ℓ) f₁
                    ((ladicRationalization ℓ L (strictChart ι₁ f₁)).obj K)),
              IsVanishingCyclesProperExchange (Profinite.padicAlgClRingObj ℓ) φ hi.toCommSq _ θE ∧
                IsProperExchangeCoefficientCompatible
                  (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) S₁ S₂ a a'
                  ((L(Mod.extendScalars (coefficientMap
                    (padicIntegersRingObjToContinuousMapRingObj ℓ L)
                    (strictChart ι₁ f₁)))).obj K) θL.hom₃ θE.hom₃ ∧
                IsIso θE.hom₁ ∧ IsIso θE.hom₂ ∧ IsIso θE.hom₃

/-- For the identity chart of the end trait and a finite coefficient ring in which the residue
characteristic is invertible, specialization `Li^* Λ ⟶ ΨΛ` is invertible, the action on `ΨΛ`
corresponds to the trivial action on `Λ[0]`, and `ΦΛ = 0`. -/
def StrictIdentityTraitCyclesStatement : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (k : Type u) [Field k], IsUnit (ringChar k : T) →
    IsIso (nearbySpecialization (Profinite.continuousMapRingObj T)
        (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) (𝟙_ _)) ∧
      IsZero (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k)))) (𝟙_ _)) ∧
      ∀ (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
        L((strictChartSpecialGalois (𝟙 (Spec (.of (endRing k)))) σ
            hσ)^*⟦Profinite.continuousMapRingObj T⟧).map
            (nearbySpecialization (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k)
              (𝟙 (Spec (.of (endRing k)))) (𝟙_ _)) ≫
          nearbyCyclesAction (Profinite.continuousMapRingObj T) (𝟙 (Spec (.of (endRing k))))
            (𝟙_ _) σ hσ =
        ((L((strictChartSpecialGalois (𝟙 (Spec (.of (endRing k)))) σ
            hσ)^*⟦Profinite.continuousMapRingObj T⟧)).mapIso
            (specialFibreUnitIso (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k)
              (𝟙 (Spec (.of (endRing k))))) ≪≫
          leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
            (strictChartSpecialGalois (𝟙 (Spec (.of (endRing k)))) σ hσ) ≪≫
          (specialFibreUnitIso (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k)
            (𝟙 (Spec (.of (endRing k))))).symm).hom ≫
          nearbySpecialization (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k)
            (𝟙 (Spec (.of (endRing k)))) (𝟙_ _)

/-- Change of strictly henselian trait for vanishing cycles (SGA 4½, *Th. finitude*, Prop. 3.7),
with finite coefficients: for a model over another strictly henselian trait mapping to the chart
model with geometric generic field `Ω_a`, by a morphism of models whose map of total spaces is
the map `gt` along which the complex is pulled back, with cartesian squares as below, the
pullback of the vanishing-cycles triangle is compared with the vanishing-cycles triangle of the
pulled-back complex, invertibly at complexes of étale origin. -/
def VanishingCyclesTraitChangeStatement : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (k : Type u) [Field k] [IsDiscreteValuationRing (endStrictRing k)]
    [IsStrictlyHenselianLocalRing (endStrictRing k)]
    (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X : Scheme.{u})
    (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType (strictChartStructure ι f)]
    [QuasiCompact (strictChartStructure ι f)] [IsSeparated (strictChartStructure ι f)]
    (R₂ : Type u) [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    [IsStrictlyHenselianLocalRing R₂] (ι' : endStrictRing k →+* R₂) [IsLocalHom ι'],
    Function.Injective ι' →
    IsLocalRing.maximalIdeal R₂ = (IsLocalRing.maximalIdeal (endStrictRing k)).map ι' →
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ n : ℕ, (n : IsLocalRing.ResidueField (endStrictRing k)) = 0 → p ∣ n) →
      IsUnit (p : T) →
    ∀ (Ω₂ : Type u) [Field Ω₂] [IsAlgClosed Ω₂] (a₂ : R₂ →+* Ω₂), Function.Injective a₂ →
      (letI := a₂.toAlgebra; Algebra.IsAlgebraic R₂ Ω₂) →
    ∀ c : algebraicGenericClosure k →+* Ω₂,
      c.comp ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
        (endStrictRing k).subtype) = a₂.comp ι' →
    ∀ (κ : Type u) [Field κ] [IsSepClosed κ] (b₂ : R₂ →+* κ),
      RingHom.ker b₂ = IsLocalRing.maximalIdeal R₂ →
    ∀ (Z Z' G : Scheme.{u}) (j : G ⟶ Z) (i : Z' ⟶ Z) (gt : Z ⟶ strictChart ι f)
      (gs : Z' ⟶ strictChartSpecial ι f)
      (ψ : (selfNearbyModel j i).Hom (algebraicTraitNearbyModel ι f) gt gs)
      (_ : ψ.total = gt) (sq : CommSq i gs gt (algebraicTraitNearbyModel ι f).i)
      (q₂ : Z ⟶ Spec (.of R₂)) (g₂ : G ⟶ Spec (.of Ω₂)),
      IsPullback j g₂ q₂ (Spec.map (CommRingCat.ofHom a₂)) →
    ∀ p₂ : Z' ⟶ Spec (.of κ), IsPullback i p₂ q₂ (Spec.map (CommRingCat.ofHom b₂)) →
      IsPullback gt q₂ (strictChartStructure ι f) (Spec.map (CommRingCat.ofHom ι')) →
      ψ.generic ≫ pullback.snd (strictChartGenericPoint ι f)
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))) =
        g₂ ≫ Spec.map (CommRingCat.ofHom c) →
    ∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
        Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))),
      DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
          ((finiteCoefficientDerivedEquivalence _ T).functor.obj
            (L(((algebraicTraitNearbyModel ι f).ε)^*⟦Profinite.continuousMapRingObj T⟧).obj K)) →
      ∃ θ : (L((gs)^*⟦Profinite.continuousMapRingObj T⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle (Profinite.continuousMapRingObj T) f K) ⟶
        chosenCoconeTriangle (selfModelSpecialization (Profinite.continuousMapRingObj T) j i
          (L((gt)^*⟦Profinite.continuousMapRingObj T⟧).obj K)),
        θ.hom₁ = (pullbackSquareComparison (Profinite.continuousMapRingObj T) sq).hom.app K ∧
          θ.hom₂ = (ψ.pullbackExchange (Profinite.continuousMapRingObj T)).app K ∧
          IsIso θ.hom₂ ∧ IsIso θ.hom₃

end Langlands.Henniart.Laumon
