import Langlands.Correspondence.Laumon.NearbyCycles
import WeilConjectures.Compactification.Defs
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp

/-!
# Isolated points of the support of nearby cycles

A morphism `h : X ⟶ Y` over `Spec A` induces maps of the strict charts, of their generic and
special fibres and of the nearby-cycles models. For a compactification `X ⟶ Z ⟶ Y` of `h`, the
zero extension of a complex on `X^nr` is pushed forward along the proper map `Z^nr ⟶ Y^nr`.
Laumon's Lemme (2.5.3.2) splits the stalk at an isolated point of the support of the source
nearby cycles off the target nearby stalk.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)

section ChartMaps

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The map `u × 𝟙 : X₁^nr ⟶ X₂^nr` of strict charts induced by a morphism `u` over `Spec A`. -/
def strictChartMap : strictChart ι f₁ ⟶ strictChart ι f₂ :=
  pullback.map f₁ _ f₂ _ u (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hu])
    (by rw [Category.comp_id, Category.id_comp])

theorem strictChartMap_structure :
    strictChartMap ι u hu ≫ strictChartStructure ι f₂ = strictChartStructure ι f₁ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem strictChartMap_projection :
    strictChartMap ι u hu ≫ strictChartProjection ι f₂ = strictChartProjection ι f₁ ≫ u :=
  pullback.lift_fst _ _ _

/-- The map of the generic fibres over `K^nr` induced by `u`. -/
def strictChartGenericMap : strictChartGeneric ι f₁ ⟶ strictChartGeneric ι f₂ :=
  pullback.map _ _ _ _ (strictChartMap ι u hu) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, strictChartMap_structure]) (by rw [Category.comp_id, Category.id_comp])

/-- The map of the special fibres induced by `u`. -/
def strictChartSpecialMap : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂ :=
  pullback.map _ _ _ _ (strictChartMap ι u hu) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, strictChartMap_structure]) (by rw [Category.comp_id, Category.id_comp])

theorem strictChartGenericMap_point :
    strictChartGenericMap ι u hu ≫ strictChartGenericPoint ι f₂ = strictChartGenericPoint ι f₁ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The map of the geometric generic fibres induced by `u`. -/
def traitNearbyGenericMap : traitNearbyGeneric ι f₁ ⟶ traitNearbyGeneric ι f₂ :=
  pullback.map _ _ _ _ (strictChartGenericMap ι u hu) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, strictChartGenericMap_point])
    (by rw [Category.comp_id, Category.id_comp])

theorem traitNearbyGenericMap_comm :
    traitNearbyGenericMap ι u hu ≫ (traitNearbyModel ι f₂).j =
      (traitNearbyModel ι f₁).j ≫ strictChartMap ι u hu := by
  change traitNearbyGenericMap ι u hu ≫ (pullback.fst _ _ ≫ pullback.fst _ _) =
    (pullback.fst _ _ ≫ pullback.fst _ _) ≫ strictChartMap ι u hu
  simp only [traitNearbyGenericMap, strictChartGenericMap, pullback.lift_fst_assoc,
    pullback.lift_fst, Category.assoc]

/-- The morphism of nearby-cycles models induced by `u`. -/
def traitNearbyModelMap :
    (traitNearbyModel ι f₁).Hom (traitNearbyModel ι f₂) (strictChartMap ι u hu)
      (strictChartSpecialMap ι u hu) where
  total := strictChartMap ι u hu
  generic := traitNearbyGenericMap ι u hu
  comm_j := traitNearbyGenericMap_comm ι u hu
  comm_i := pullback.lift_fst _ _ _
  comm_ε := traitNearbyGenericMap_comm ι u hu

/-- The square of `u` and the two chart projections is Cartesian. -/
theorem isPullback_strictChartMap :
    IsPullback (strictChartMap ι u hu) (strictChartProjection ι f₁) (strictChartProjection ι f₂) u := by
  subst hu
  have s : IsPullback (strictChartMap ι u rfl ≫ strictChartStructure ι f₂)
      (strictChartProjection ι (u ≫ f₂)) (Spec.map (CommRingCat.ofHom ι)) (u ≫ f₂) := by
    rw [strictChartMap_structure]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right s (strictChartMap_projection ι u rfl)
    (IsPullback.of_hasPullback f₂ (Spec.map (CommRingCat.ofHom ι))).flip

instance isOpenImmersion_strictChartMap [IsOpenImmersion u] :
    IsOpenImmersion (strictChartMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_strictChartMap ι u hu).flip
    inferInstance

end ChartMaps

section Isolated

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) {h : X ⟶ Y} (c : Compactification h)

theorem compactification_i_structure : c.i ≫ c.g ≫ g = h ≫ g :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) c.comm.symm)

/-- The open immersion `X^nr ⟶ Z^nr` of strict charts of a compactification. -/
abbrev compactificationChartOpen : strictChart ι (h ≫ g) ⟶ strictChart ι (c.g ≫ g) :=
  strictChartMap ι c.i (compactification_i_structure g c)

/-- The proper map `Z^nr ⟶ Y^nr` of strict charts of a compactification. -/
abbrev compactificationChartProper : strictChart ι (c.g ≫ g) ⟶ strictChart ι g :=
  strictChartMap ι c.g rfl

instance : IsOpenImmersion (compactificationChartOpen ι g c) :=
  haveI := c.isOpenImmersion
  isOpenImmersion_strictChartMap ι c.i _

theorem strictChartSpecialMap_compactification :
    strictChartSpecialMap ι c.i (compactification_i_structure g c) ≫
        strictChartSpecialMap ι (f₂ := g) c.g rfl =
      strictChartSpecialMap ι (f₂ := g) h rfl := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [strictChartSpecialMap, strictChartMap, c.comm]
    · simp [strictChartSpecialMap, strictChartMap]
  · simp [strictChartSpecialMap]

/-- The zero extension `j_! K` of a complex on `X^nr` to the compactified chart `Z^nr`. -/
abbrev compactifiedZeroExtension
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :=
  D((compactificationChartOpen ι g c)_!open⟦Λ⟧).obj K

/-- The canonical map `j_! K ⟶ Rj_* K` along the open immersion `j : X^nr ⟶ Z^nr`: the adjoint of
the inverse of the unit `K ⟶ Lj^* j_! K`, which is an isomorphism. -/
def compactifiedZeroExtensionToDirectImage
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :
    compactifiedZeroExtension ι Λ g c K ⟶ R((compactificationChartOpen ι g c)_*⟦Λ⟧).obj K :=
  (derivedUpperStarLowerStarAdjunction Λ (compactificationChartOpen ι g c)).homEquiv _ _
    (inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
      (compactificationChartOpen ι g c)).unit.app K))

/-- The comparison `Ψ_Y(Rḡ_* j_! K) ⟶ Ψ_Y(R(ḡ ∘ j)_* K)` of nearby cycles on `Y^nr`, induced by
`j_! K ⟶ Rj_* K` and the composition of direct images. -/
def compactifiedNearbyComparison
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :
    ((traitNearbyModel ι g).nearbyCycles Λ).obj
        (R((compactificationChartProper ι g c)_*⟦Λ⟧).obj (compactifiedZeroExtension ι Λ g c K)) ⟶
      ((traitNearbyModel ι g).nearbyCycles Λ).obj
        (R((compactificationChartOpen ι g c ≫ compactificationChartProper ι g c)_*⟦Λ⟧).obj K) :=
  ((traitNearbyModel ι g).nearbyCycles Λ).map
    (R((compactificationChartProper ι g c)_*⟦Λ⟧).map
        (compactifiedZeroExtensionToDirectImage ι Λ g c K) ≫
      (rightDerivedLowerStarComp Λ (compactificationChartOpen ι g c)
        (compactificationChartProper ι g c)).hom.app K)

/-- The proper exchange `Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` (SGA 7 XIII (2.1.7.1)) of the
compactified model morphism. -/
abbrev compactifiedProperExchange
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :=
  ((traitNearbyModelMap ι c.g (rfl : c.g ≫ g = c.g ≫ g)).pushforwardExchange Λ).app
    (compactifiedZeroExtension ι Λ g c K)

variable {F : Type u} [Field F] (x : Spec (.of F) ⟶ strictChartSpecial ι (h ≫ g))

/-- The restriction of the target nearby stalk at `ȳ = h_s(x)` to the source nearby stalk at `x`.
It is the stalk at `ȳ` of the proper exchange, followed by the restriction of the stalk at `ȳ`
of `Rḡ_{s*} Ψ_Z(j_! K)` to the stalk at the image of `x` in `Z_s` (the counit of the special-fibre
adjunction), the pullback exchange of the open immersion of models, and the inverse of the unit
`K ⟶ Lj^* j_! K`. -/
def isolatedNearbyStalkRestriction
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :
    L((x ≫ strictChartSpecialMap ι (f₂ := g) h rfl)^*⟦Λ⟧).obj
        (((traitNearbyModel ι g).nearbyCycles Λ).obj
          (R((compactificationChartProper ι g c)_*⟦Λ⟧).obj (compactifiedZeroExtension ι Λ g c K))) ⟶
      L((x)^*⟦Λ⟧).obj (((traitNearbyModel ι (h ≫ g)).nearbyCycles Λ).obj K) :=
  let si := strictChartSpecialMap ι c.i (compactification_i_structure g c)
  let sg := strictChartSpecialMap ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  let φi := traitNearbyModelMap ι c.i (compactification_i_structure g c)
  let K₀ := compactifiedZeroExtension ι Λ g c K
  let G := ((traitNearbyModel ι (c.g ≫ g)).nearbyCycles Λ).obj K₀
  have hxy : (x ≫ si) ≫ sg = x ≫ strictChartSpecialMap ι (f₂ := g) h rfl := by
    rw [Category.assoc, strictChartSpecialMap_compactification]
  L((x ≫ strictChartSpecialMap ι (f₂ := g) h rfl)^*⟦Λ⟧).map (compactifiedProperExchange ι Λ g c K) ≫
    (leftDerivedUpperStarCompOfEq Λ hxy).hom.app (R((sg)_*⟦Λ⟧).obj G) ≫
    L((x ≫ si)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ sg).counit.app G) ≫
    (leftDerivedUpperStarComp Λ x si).hom.app G ≫
    L((x)^*⟦Λ⟧).map ((φi.pullbackExchange Λ).app K₀) ≫
    L((x)^*⟦Λ⟧).map (((traitNearbyModel ι (h ≫ g)).nearbyCycles Λ).map
      (inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
        (compactificationChartOpen ι g c)).unit.app K)))

end Isolated

/-- **Laumon, Lemme (2.5.3.2)**, on the strict charts with `ℚ̄_ℓ` coefficients. Let `g : Y ⟶ Spec A`
and `h : X ⟶ Y` have separated finite-type strict charts over the strict trait, with `h` proper on
the generic fibres over `K^nr`, and let `X ⟶[j] Z ⟶[ḡ] Y` be a compactification of `h`. For every
bounded constructible complex `K` on `X^nr`:

* the proper exchange `Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` is an isomorphism;
* the comparison `Ψ_Y(Rḡ_* j_! K) ⟶ Ψ_Y(R(ḡ ∘ j)_* K)` induced by `j_! K ⟶ Rj_* K` is an
  isomorphism;
* for a geometric point `x` of `X_s` at a closed point, isolated in the intersection of the
  support of `Ψ_X(K)` with the fibre of `h_s` through it, the restriction from the target stalk
  at `h_s(x)` to the source stalk `Ψ_X(K)_x` is a split epimorphism. -/
def IsolatedNearbyCyclesSummandStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k], ringChar k ≠ ℓ →
    ∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X Y : Scheme.{u})
      (g : Y ⟶ Spec (.of A)) (h : X ⟶ Y)
      [LocallyOfFiniteType (strictChartStructure ι g)] [QuasiCompact (strictChartStructure ι g)]
      [IsSeparated (strictChartStructure ι g)]
      [LocallyOfFiniteType (strictChartStructure ι (h ≫ g))]
      [QuasiCompact (strictChartStructure ι (h ≫ g))]
      [IsSeparated (strictChartStructure ι (h ≫ g))],
      IsProper (strictChartGenericMap ι (f₂ := g) h rfl) →
      ∀ (c : Compactification h)
        (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
          (strictChart ι (h ≫ g))) Ab.{u + 1})
          (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι (h ≫ g))))),
        boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
          (strictChart ι (h ≫ g))) K →
        IsIso (compactifiedProperExchange ι (Profinite.padicAlgClRingObj ℓ) g c K) ∧
        IsIso (compactifiedNearbyComparison ι (Profinite.padicAlgClRingObj ℓ) g c K) ∧
        ∀ (F : Type u) [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι (h ≫ g)),
          IsClosed ({x (IsLocalRing.closedPoint F)} : Set (strictChartSpecial ι (h ≫ g))) →
          (∃ U : (strictChartSpecial ι (h ≫ g)).Opens, x (IsLocalRing.closedPoint F) ∈ U ∧
            ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
              (w : Spec (.of Ω) ⟶ strictChartSpecial ι (h ≫ g)),
              w (IsLocalRing.closedPoint Ω) ∈ U →
              strictChartSpecialMap ι (f₂ := g) h rfl (w (IsLocalRing.closedPoint Ω)) =
                strictChartSpecialMap ι (f₂ := g) h rfl (x (IsLocalRing.closedPoint F)) →
              w (IsLocalRing.closedPoint Ω) ≠ x (IsLocalRing.closedPoint F) →
              IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
                (((traitNearbyModel ι (h ≫ g)).nearbyCycles
                  (Profinite.padicAlgClRingObj ℓ)).obj K))) →
          IsSplitEpi (isolatedNearbyStalkRestriction ι (Profinite.padicAlgClRingObj ℓ) g c x K)

end Langlands.Henniart.Laumon
