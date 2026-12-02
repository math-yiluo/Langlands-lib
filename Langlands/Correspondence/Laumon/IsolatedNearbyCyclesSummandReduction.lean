import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement
import Langlands.Correspondence.Laumon.CompactifiedProperExchange
import Langlands.Correspondence.Laumon.CompactifiedNearbyComparison
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import WeilConjectures.SixFunctors.NearbyCycles.OpenExchange

/-!
# Laumon's Lemme (2.5.3.2) from proper exchange, finiteness and an isolated support

This module proves `IsolatedNearbyCyclesSummandReductionStatement`: the proper exchange of
vanishing cycles with `ℓ`-adic coefficients (`VanishingCyclesAdicProperExchangeStatement`), the
constructibility of nearby cycles on the strict charts
(`StrictNearbyCyclesBoundedConstructibleStatement`) and the splitting at an isolated point of the
support (`IsolatedSupportCounitSplitStatement`) imply `IsolatedNearbyCyclesSummandStatement`.

The first two conjuncts of the conclusion of `IsolatedNearbyCyclesSummandStatement` use
`isIso_compactifiedProperExchange_of_adicProperExchange` and `isIso_compactifiedNearbyComparison`.
For the third, the restriction `isolatedNearbyStalkRestriction` is a composite of isomorphisms
and of the stalk at the image of `x` in `Z_s` of the special-fibre counit
`Lḡ_s^* Rḡ_{s*} Ψ_Z(j_! K) ⟶ Ψ_Z(j_! K)`. The stalk of the counit is a split
epimorphism by `IsolatedSupportCounitSplitStatement`, applied over the residue field of the strict
trait to the proper map `Z_s ⟶ Y_s` and to `Ψ_Z(j_! K)`, which is bounded constructible by
`StrictNearbyCyclesBoundedConstructibleStatement`. The open neighbourhood of `x` in `X_s` is
carried to `Z_s` by the open immersion `X_s ⟶ Z_s`, along which `Ψ_Z(j_! K)` restricts to
`Ψ_X(K)`.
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

section Residue

variable (k : Type u) [Field k]

/-- The field structure of the residue ring `R^nr / (t)` of the strict trait. -/
abbrev strictResidueField : Field (strictResidueRing k) := Ideal.Quotient.field _

/-- The residue field of the strict trait has the characteristic of `k`. -/
theorem ringChar_strictResidueRing : ringChar (strictResidueRing k) = ringChar k := by
  have := charP_of_injective_ringHom (strictResidueBaseHom k).injective (ringChar k)
  exact ringChar.eq _ _

end Residue

section SpecialFibres

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)

/-- The structure map of the special fibre `X_s` of a strict chart to the residue field of the
strict trait. -/
abbrev strictChartSpecialStructure {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    strictChartSpecial ι f ⟶ Spec (.of (strictResidueRing k)) :=
  pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The map of special fibres of a proper morphism is proper. -/
theorem isProper_strictChartSpecialMap [IsProper u] : IsProper (strictChartSpecialMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_strictChartSpecialMap ι u hu)
    (isProper_strictChartMap ι u hu)

/-- The special fibre of a strict chart locally of finite type is a Jacobson space. -/
theorem jacobsonSpace_strictChartSpecial (f : X₁ ⟶ Spec (.of A))
    [LocallyOfFiniteType (strictChartStructure ι f)] :
    JacobsonSpace (strictChartSpecial ι f) := by
  let _ := strictResidueField k
  have : LocallyOfFiniteType (strictChartSpecialStructure ι f) := inferInstance
  have : IsJacobsonRing (strictResidueRing k) :=
    isJacobsonRing_iff_prime_eq.mpr fun P _ ↦
      @Ideal.jacobson_eq_self_of_isMaximal _ _ P
        (@IsArtinianRing.isMaximal_of_isPrime _ _ P _ DivisionRing.instIsArtinianRing)
  have : JacobsonSpace (Spec (.of (strictResidueRing k))) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp this
  exact LocallyOfFiniteType.jacobsonSpace (strictChartSpecialStructure ι f)

/-- For an open immersion `u` and a strict chart of `X₂` locally of finite type over the strict
trait, the map of special fibres sends closed points of the special fibre of `X₁` to closed
points of the special fibre of `X₂`. -/
theorem isClosed_singleton_strictChartSpecialMap [IsOpenImmersion u]
    [LocallyOfFiniteType (strictChartStructure ι f₂)] (p : strictChartSpecial ι f₁)
    (hp : IsClosed ({p} : Set (strictChartSpecial ι f₁))) :
    IsClosed ({strictChartSpecialMap ι u hu p} : Set (strictChartSpecial ι f₂)) := by
  have := jacobsonSpace_strictChartSpecial ι f₂
  have := isOpenImmersion_strictChartSpecialMap ι u hu
  have h := (strictChartSpecialMap ι u hu).isOpenEmbedding.preimage_closedPoints
  have hmem : p ∈ (strictChartSpecialMap ι u hu) ⁻¹' closedPoints (strictChartSpecial ι f₂) := by
    rw [h]
    exact hp
  exact hmem

end SpecialFibres

section Compactification

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) {h : X ⟶ Y} (c : Compactification h)

/-- Nearby cycles commute with the restriction along the open immersion `X^nr ⟶ Z^nr` of a
compactification: the pullback exchange of the morphism of models is an isomorphism. -/
theorem isIso_pullbackExchange_compactificationOpen :
    IsIso ((traitNearbyModelMap ι c.i (compactification_i_structure g c)).pullbackExchange Λ) := by
  have : IsOpenImmersion (traitNearbyModelMap ι c.i (compactification_i_structure g c)).total :=
    isOpenImmersion_strictChartMap ι c.i (compactification_i_structure g c)
  exact NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion Λ
    (traitNearbyModelMap ι c.i (compactification_i_structure g c))
    (isPullback_traitNearbyGenericMap ι c.i (compactification_i_structure g c)).flip

/-- The stalk of `Ψ_Z(j_! K)` at a geometric point of `Z_s` factoring through `X_s` is the stalk of
`Ψ_X(K)`; in particular it vanishes when the latter does. -/
theorem isZero_compactifiedNearbyStalk
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g)))))
    {Ω : Type u} [Field Ω] (w : Spec (.of Ω) ⟶ strictChartSpecial ι (h ≫ g))
    (hw : IsZero (L((w)^*⟦Λ⟧).obj (((traitNearbyModel ι (h ≫ g)).nearbyCycles Λ).obj K))) :
    IsZero (L((w ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))^*⟦Λ⟧).obj
      (((traitNearbyModel ι (c.g ≫ g)).nearbyCycles Λ).obj
        (compactifiedZeroExtension ι Λ g c K))) := by
  have := isIso_pullbackExchange_compactificationOpen ι Λ g c
  refine hw.of_iso ((leftDerivedUpperStarComp Λ w _).app _ ≪≫ L((w)^*⟦Λ⟧).mapIso
    (asIso (((traitNearbyModelMap ι c.i (compactification_i_structure g c)).pullbackExchange
      Λ).app (compactifiedZeroExtension ι Λ g c K))) ≪≫ L((w)^*⟦Λ⟧).mapIso
    (((traitNearbyModel ι (h ≫ g)).nearbyCycles Λ).mapIso
      (asIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
        (compactificationChartOpen ι g c)).unit.app K)).symm))

/-- The map of special fibres of a compactification `X ⟶ Z ⟶ Y` sends a point of `X_s` to its
image under `h_s`. -/
theorem strictChartSpecialMap_compactification_apply
    (p : strictChartSpecial ι (h ≫ g)) :
    strictChartSpecialMap ι (f₂ := g) c.g rfl
        (strictChartSpecialMap ι c.i (compactification_i_structure g c) p) =
      strictChartSpecialMap ι (f₂ := g) h rfl p := by
  rw [← Scheme.Hom.comp_apply, strictChartSpecialMap_compactification]

end Compactification

section Assembly

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) {h : X ⟶ Y} (c : Compactification h)

/-- **Laumon, Lemme (2.5.3.2), splitting at an isolated point, from its inputs.** If nearby cycles
of bounded constructible complexes on strict charts are bounded constructible, the stalk at an
isolated point of the support splits off the stalk of a proper direct image, and the proper
exchange `Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` is an isomorphism, then the restriction from the
target nearby stalk at `h_s(x)` to the source nearby stalk at an isolated point `x` is a split
epimorphism. -/
theorem isSplitEpi_isolatedNearbyStalkRestriction
    (I3 : StrictNearbyCyclesBoundedConstructibleStatement.{u})
    (I2 : IsolatedSupportCounitSplitStatement.{u})
    (ℓ : ℕ) [Fact ℓ.Prime] [Finite k] (hℓ : ringChar k ≠ ℓ)
    [LocallyOfFiniteType (strictChartStructure ι g)] [QuasiCompact (strictChartStructure ι g)]
    [IsSeparated (strictChartStructure ι g)]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι (h ≫ g))) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι (h ≫ g)))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (strictChart ι (h ≫ g))) K)
    [IsIso (compactifiedProperExchange ι (Profinite.padicAlgClRingObj ℓ) g c K)]
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι (h ≫ g))
    (hx : IsClosed ({x (IsLocalRing.closedPoint F)} : Set (strictChartSpecial ι (h ≫ g))))
    (hU : ∃ U : (strictChartSpecial ι (h ≫ g)).Opens, x (IsLocalRing.closedPoint F) ∈ U ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (w : Spec (.of Ω) ⟶ strictChartSpecial ι (h ≫ g)),
        w (IsLocalRing.closedPoint Ω) ∈ U →
        strictChartSpecialMap ι (f₂ := g) h rfl (w (IsLocalRing.closedPoint Ω)) =
          strictChartSpecialMap ι (f₂ := g) h rfl (x (IsLocalRing.closedPoint F)) →
        w (IsLocalRing.closedPoint Ω) ≠ x (IsLocalRing.closedPoint F) →
        IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
          (((traitNearbyModel ι (h ≫ g)).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).obj K))) :
    IsSplitEpi (isolatedNearbyStalkRestriction ι (Profinite.padicAlgClRingObj ℓ) g c x K) := by
  have := locallyOfFiniteType_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have := quasiCompact_strictChartStructure_of_isProper ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have : IsSeparated (strictChartStructure ι (c.g ≫ g)) := by
    rw [← strictChartMap_structure ι c.g (rfl : c.g ≫ g = c.g ≫ g)]
    infer_instance
  have hsi := isOpenImmersion_strictChartSpecialMap ι c.i (compactification_i_structure g c)
  have := isProper_strictChartSpecialMap ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have hG := I3 ℓ k hℓ A ι c.Z (c.g ≫ g) _
    (boundedConstructible_compactifiedZeroExtension ι (Profinite.padicAlgClRingObj ℓ) g c K hK)
  let _ := strictResidueField k
  have : IsSepClosed (strictResidueRing k) := isSepClosed_strictResidueRing (k := k)
  have hκ : ringChar (strictResidueRing k) ≠ ℓ := fun e ↦
    hℓ ((ringChar_strictResidueRing k).symm.trans e)
  have hxz : (x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
      (IsLocalRing.closedPoint F) =
        strictChartSpecialMap ι c.i (compactification_i_structure g c)
          (x (IsLocalRing.closedPoint F)) :=
    Scheme.Hom.comp_apply _ _ _
  have hz : IsClosed (singleton
      ((x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
        (IsLocalRing.closedPoint F)) : Set (strictChartSpecial ι (c.g ≫ g))) := by
    rw [hxz]
    exact isClosed_singleton_strictChartSpecialMap ι c.i _ _ hx
  have hiso : ∃ U : (strictChartSpecial ι (c.g ≫ g)).Opens,
      (x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
        (IsLocalRing.closedPoint F) ∈ U ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ strictChartSpecial ι (c.g ≫ g)),
        w (IsLocalRing.closedPoint Ω) ∈ U →
        strictChartSpecialMap ι (f₂ := g) c.g rfl (w (IsLocalRing.closedPoint Ω)) =
          strictChartSpecialMap ι (f₂ := g) c.g rfl
            ((x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
              (IsLocalRing.closedPoint F)) →
        w (IsLocalRing.closedPoint Ω) ≠
          (x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
            (IsLocalRing.closedPoint F) →
        IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
          (((traitNearbyModel ι (c.g ≫ g)).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).obj
            (compactifiedZeroExtension ι (Profinite.padicAlgClRingObj ℓ) g c K))) := by
    obtain ⟨U, hxU, hU⟩ := hU
    refine ⟨strictChartSpecialMap ι c.i (compactification_i_structure g c) ''ᵁ U, ?_, ?_⟩
    · rw [hxz]
      exact ⟨_, hxU, rfl⟩
    · intro Ω _ _ w hwU hwp hwne
      obtain ⟨a, haU, ha⟩ := hwU
      have H : Set.range w ⊆
          Set.range (strictChartSpecialMap ι c.i (compactification_i_structure g c)) := by
        rintro _ ⟨q, rfl⟩
        exact ⟨a, ha.trans (congrArg w (Subsingleton.elim _ _))⟩
      obtain ⟨w', rfl⟩ : ∃ w', w' ≫ strictChartSpecialMap ι c.i
          (compactification_i_structure g c) = w :=
        ⟨IsOpenImmersion.lift _ w H, IsOpenImmersion.lift_fac _ w H⟩
      apply isZero_compactifiedNearbyStalk ι _ g c K w'
      have hwz : (w' ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c))
          (IsLocalRing.closedPoint Ω) =
            strictChartSpecialMap ι c.i (compactification_i_structure g c)
              (w' (IsLocalRing.closedPoint Ω)) :=
        Scheme.Hom.comp_apply _ _ _
      rw [hwz] at ha hwp hwne
      rw [hxz] at hwp hwne
      rw [strictChartSpecialMap_compactification_apply,
        strictChartSpecialMap_compactification_apply] at hwp
      obtain rfl : a = w' (IsLocalRing.closedPoint Ω) :=
        (strictChartSpecialMap ι c.i (compactification_i_structure g c)).isOpenEmbedding.injective ha
      exact hU Ω _ haU hwp fun e ↦ hwne (congrArg _ e)
  have := I2 ℓ (strictResidueRing k) hκ _ _ (strictChartSpecialStructure ι (c.g ≫ g))
    (strictChartSpecialStructure ι g) (strictChartSpecialMap ι c.g rfl)
    (strictChartSpecialMap_point ι c.g rfl) _ hG F
    (x ≫ strictChartSpecialMap ι c.i (compactification_i_structure g c)) hz hiso
  have := isIso_pullbackExchange_compactificationOpen ι (Profinite.padicAlgClRingObj ℓ) g c
  unfold isolatedNearbyStalkRestriction
  dsimp only
  infer_instance

end Assembly

/-- **Laumon, Lemme (2.5.3.2), reduced to its three inputs.** The proper exchange of vanishing
cycles with `ℓ`-adic coefficients, the constructibility of nearby cycles on the strict charts and
the splitting at an isolated point of the support imply `IsolatedNearbyCyclesSummandStatement`. -/
theorem isolatedNearbyCyclesSummandReduction :
    IsolatedNearbyCyclesSummandReductionStatement.{u} := by
  intro H I3 I2 ℓ _ k _ _ hℓ A _ ι X Y g h _ _ _ _ _ _ hη c K hK
  have h1 := isIso_compactifiedProperExchange_of_adicProperExchange ι g c H ℓ hℓ K hK
  have h2 := isIso_compactifiedNearbyComparison ι (Profinite.padicAlgClRingObj ℓ) g c K
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_proofs h1
  · exact_mod_proofs h2
  intro F _ _ x hx hU
  have h3 := isSplitEpi_isolatedNearbyStalkRestriction ι g c I3 I2 ℓ hℓ K hK x hx hU
  exact_mod_proofs h3

end Langlands.Henniart.Laumon
