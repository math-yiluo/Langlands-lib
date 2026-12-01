import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.CategoryTheory.FunctorialCone

/-!
# Functorial cones of specialization on the strict charts

The vanishing cycles `Φ(K)` of `Langlands.Correspondence.Laumon.VanishingCycles` are the third
vertices of chosen distinguished triangles on the specialization maps `Li^* K ⟶ Ψ(K)`. This module
states, as `VanishingCyclesFunctorialConeStatement`, that specialization has functorial cones on
every strict chart, for all coefficient rings at once, carrying an arithmetic action and
coefficient comparisons that satisfy the relations of `VanishingCyclesMaps.IsEquivariant` and
`VanishingCyclesMaps.IsCoefficientCompatible` (`VanishingCyclesConeSystem`). It states as
`VanishingCyclesMapsReductionStatement` that this implies `VanishingCyclesMapsStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

variable {k : Type u} [Field k]

/-- Specialization on the chart as a natural transformation `Li^* ⟶ Ψ` of functors on the
derived category of `X^nr` (`chartSpecialization_naturality`). -/
def chartSpecializationNatTrans (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    L(((traitNearbyModel ι f).i)^*⟦Λ⟧) ⟶ (traitNearbyModel ι f).nearbyCycles Λ where
  app K := chartSpecialization Λ f K
  naturality _ _ g := (chartSpecialization_naturality Λ f g).symm

/-- Functorial cones of specialization on a chart, for all coefficient rings at once, with maps on
their third vertices `Φ'(K)`: an action `L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)` for the complexes `B` on
`X`, and coefficient comparisons `T_a Φ'(K) ⟶ Φ'(T_a K)`. The structure holds the data only;
`VanishingCyclesConeSystem.IsEquivariant` and `VanishingCyclesConeSystem.IsCoefficientCompatible`
state their relations. -/
structure VanishingCyclesConeSystem {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) where
  /-- A functorial cone `Li^* K ⟶ Ψ(K) ⟶ Φ'(K) ⟶ Li^* K[1]` of specialization. -/
  cone : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ],
    FunctorialCone (chartSpecializationNatTrans Λ (ι := ι) f)
  /-- The action `L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)` on the cone of a complex `B` on `X`. -/
  act : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        ((cone Λ).functor.obj (strictChartPullback Λ ι f B)) ⟶
      (cone Λ).functor.obj (strictChartPullback Λ ι f B)
  /-- The coefficient comparison `T_a Φ'(K) ⟶ Φ'(T_a K)` of a coefficient change `a : Λ ⟶ Λ'`. -/
  coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).obj
        ((cone Λ).functor.obj K) ⟶
      (cone Λ').functor.obj ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)

namespace VanishingCyclesConeSystem

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} (S : VanishingCyclesConeSystem ι f)

/-- The maps `L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)` are an arithmetic action compatible with the
triangles. In order: each is the third component of a morphism from the pullback of the cone
triangle to itself whose first two components are `specialFibreAction` and `nearbyCyclesAction`;
the action of `1` is the identity, up to `L(𝟙)^* ≅ 𝟭`; the action of `τ = σ * σ'` is the
composite of the actions of `σ'` and `σ`, up to `L(s_σ ≫ s_σ')^* ≅ L(s_σ')^* ⋙ L(s_σ)^*`; the
action is natural in `B`. The composition law is stated for every `τ` equal to `σ * σ'`, which is
equivalent to stating it for `σ * σ'` itself. -/
def IsEquivariant : Prop :=
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        ((S.cone Λ).triangle (strictChartPullback Λ ι f B)) ⟶
      (S.cone Λ).triangle (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧ θ.hom₂ = nearbyCyclesAction Λ f B σ hσ ∧
        θ.hom₃ = S.act Λ B σ hσ) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp ι = ι),
    ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
      S.act Λ B 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          ((S.cone Λ).functor.obj (strictChartPullback Λ ι f B))) e) ≫
        (leftDerivedUpperStarId Λ _).hom.app _) ∧
  (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ σ' τ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι),
    τ = σ * σ' →
    ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
        strictChartSpecialGalois f τ hτ,
      S.act Λ B τ hτ = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (S.act Λ B σ' hσ') ≫ S.act Λ B σ hσ) ∧
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {B B' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        ((S.cone Λ).functor.map (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫ S.act Λ B' σ hσ =
      S.act Λ B σ hσ ≫ (S.cone Λ).functor.map (L((strictChartProjection ι f)^*⟦Λ⟧).map g)

/-- The coefficient comparisons are compatible with the triangles, the cone functors and the
action. In order: the comparison is the third component of a morphism of triangles over the
pullback isomorphism and the coefficient comparison of nearby cycles; it is natural in `K`; it
intertwines the actions on `Φ'(B^nr)` and `Φ'((T_a B)^nr)`; it is transitive for composite
coefficient changes. -/
def IsCoefficientCompatible : Prop :=
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
        ((S.cone Λ).triangle K) ⟶
      (S.cone Λ').triangle ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = chartNearbyCyclesCoefficientMap f a K ∧ θ.hom₃ = S.coeff a K) ∧
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        ((S.cone Λ).functor.map g) ≫ S.coeff a K' =
      S.coeff a K ≫
        (S.cone Λ').functor.map ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map g)) ∧
  (∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.act Λ B σ hσ) ≫
        S.coeff a (strictChartPullback Λ ι f B) ≫ (S.cone Λ').functor.map
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
          ((S.cone Λ).functor.obj (strictChartPullback Λ ι f B)) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map
          (S.coeff a (strictChartPullback Λ ι f B) ≫ (S.cone Λ').functor.map
            ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)) ≫
        S.act Λ' ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ) ∧
  ∀ {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
    (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
    (hc : a ≫ b = c) (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    S.coeff c K ≫
        (S.cone Λ'').functor.map ((coefficientChangeCompIso a b c hc (strictChart ι f)).hom.app K) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          ((S.cone Λ).functor.obj K) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map (S.coeff a K) ≫
        S.coeff b ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)

end VanishingCyclesConeSystem

/-- **Functorial cones of specialization on the strict charts**, a premise for the pro-étale
setting with condensed coefficients (motivated by the cone construction of SGA 7 XIII (1.4.2),
pp. 97–98, for equivariant complexes over a fixed coefficient ring): for every strict chart there
is `S : VanishingCyclesConeSystem ι f`, functorial cones of specialization for all coefficient
rings with an action and coefficient comparisons, such that `S.IsEquivariant` and
`S.IsCoefficientCompatible`. -/
def VanishingCyclesFunctorialConeStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    ∃ S : VanishingCyclesConeSystem ι f, S.IsEquivariant ∧ S.IsCoefficientCompatible

/-- **Maps on the vanishing cycles from functorial cones**: `VanishingCyclesFunctorialConeStatement`
implies `VanishingCyclesMapsStatement`, in the same universe `u`. -/
def VanishingCyclesMapsReductionStatement : Prop :=
  VanishingCyclesFunctorialConeStatement.{u} → VanishingCyclesMapsStatement.{u}

end Langlands.Henniart.Laumon
