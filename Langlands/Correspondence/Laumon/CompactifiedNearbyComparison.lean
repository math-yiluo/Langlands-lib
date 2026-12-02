import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import Langlands.Correspondence.Laumon.ZeroExtensionDirectImage
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.NearbyCycles.RestrictOpens

/-!
# The comparison of nearby cycles for a compactification

Let `g : Y ⟶ Spec A`, `h : X ⟶ Y` and a compactification `X ⟶[j] Z ⟶[ḡ] Y` of `h`. If the map
`h_η` of generic fibres of the strict charts over `K^nr` is proper, the comparison
`compactifiedNearbyComparison : Ψ_Y(Rḡ_* j_! K) ⟶ Ψ_Y(R(ḡ ∘ j)_* K)` is an isomorphism for every
complex `K` on `X^nr` (`isIso_compactifiedNearbyComparison`): the second claim of Laumon's
Lemme (2.5.3.2), as stated in `IsolatedNearbyCyclesSummandStatement`.

Nearby cycles `Ψ_Y = Li^* ∘ Rj_{Y*} ∘ Lε_Y^*` only see the pullback along the weakly étale map
`ε_Y` of the geometric generic fibre. Weakly étale base change along the Cartesian square of `ε_Z`,
`ε_Y`, `ḡ` and the map `ḡ_η̄` of geometric generic fibres reduces the claim to the invertibility of
`Lε_Z^*` applied to the canonical map `j_! K ⟶ Rj_* K` on `Z^nr`. The map `j_η̄ : X_η̄ ⟶ Z_η̄` is
an open immersion and proper, as `h_η = ḡ_η ∘ j_η` is proper and `ḡ_η` separated. So `Z_η̄` is
covered by `X_η̄` and the open complement of its closed image. On `X_η̄`, `Lε_X^* Lj^*` inverts the
canonical map; on the complement both sides vanish.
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
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Compactification

variable {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of A)) {h : X ⟶ Y} (c : Compactification h)

/-- The maps of generic fibres of `j` and `ḡ` compose to that of `h`. -/
theorem strictChartGenericMap_compactification :
    strictChartGenericMap ι c.i (compactification_i_structure g c) ≫
        strictChartGenericMap ι (f₂ := g) c.g rfl =
      strictChartGenericMap ι (f₂ := g) h rfl :=
  (strictChartGenericMap_comp ι _ _ _ _).trans
    (strictChartGenericMap_eq_of_eq ι _ _ _ c.comm.symm)

/-- If `h` is proper on the generic fibres over `K^nr`, so is the open immersion `j` of a
compactification: `h_η = ḡ_η ∘ j_η` with `ḡ_η` separated. -/
theorem isProper_strictChartGenericMap_compactification
    [IsProper (strictChartGenericMap ι (f₂ := g) h rfl)] :
    IsProper (strictChartGenericMap ι c.i (compactification_i_structure g c)) := by
  have : IsProper (strictChartGenericMap ι c.i (compactification_i_structure g c) ≫
      strictChartGenericMap ι (f₂ := g) c.g rfl) := by
    rw [strictChartGenericMap_compactification]
    infer_instance
  exact IsProper.of_comp _ (strictChartGenericMap ι (f₂ := g) c.g rfl)

/-- If an open `V` of the geometric generic fibre `Z_η̄` misses the range of
`j_η̄ : X_η̄ ⟶ Z_η̄`, then the image of `V` in `Z^nr` misses the range of `j : X^nr ⟶ Z^nr`:
`j_η̄` is the base change of `j` along `ε : Z_η̄ ⟶ Z^nr`. -/
theorem disjoint_range_compactificationChartOpen
    (V : (traitNearbyModel ι (c.g ≫ g)).generic.Opens)
    (hV : Disjoint (Set.range (traitNearbyGenericMap ι c.i
      (compactification_i_structure g c)).base) (V : Set (traitNearbyModel ι (c.g ≫ g)).generic)) :
    Disjoint (Set.range (compactificationChartOpen ι g c).base)
      (Set.range (V.ι ≫ (traitNearbyModel ι (c.g ≫ g)).ε).base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨v, hv⟩
  obtain ⟨p, -, hp⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_traitNearbyGenericMap ι c.i (compactification_i_structure g c)) x (V.ι.base v)
    hv.symm
  refine hV.ne_of_mem ⟨p, rfl⟩ ?_ hp
  exact v.2

/-- The map `j_! K ⟶ Rj_* K` becomes invertible after pullback to the geometric generic fibre
`Z_η̄` of the compactified chart, if `h` is proper on the generic fibres. -/
theorem isIso_leftDerivedUpperStar_map_compactifiedZeroExtensionToDirectImage
    [IsProper (strictChartGenericMap ι (f₂ := g) h rfl)]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :
    IsIso (L(((traitNearbyModel ι (c.g ≫ g)).ε)^*⟦Λ⟧).map
      (compactifiedZeroExtensionToDirectImage ι Λ g c K)) := by
  have : IsProper (strictChartGenericMap ι c.i (compactification_i_structure g c)) :=
    isProper_strictChartGenericMap_compactification ι g c
  have : IsProper (traitNearbyGenericMap ι c.i (compactification_i_structure g c)) :=
    isProper_traitNearbyGenericMap ι _ _
  have hcl : IsClosed (Set.range (traitNearbyGenericMap ι c.i
      (compactification_i_structure g c)).base) :=
    (traitNearbyGenericMap ι c.i (compactification_i_structure g c)).isClosedMap.isClosed_range
  apply isIso_of_forall_exists_isIso_leftDerivedUpperStar_map_of_isOpenImmersion
  intro z
  by_cases hz : z ∈ Set.range (traitNearbyGenericMap ι c.i (compactification_i_structure g c)).base
  · have hj : IsOpenImmersion (traitNearbyGenericMap ι c.i (compactification_i_structure g c)) :=
      isOpenImmersion_traitNearbyGenericMap ι c.i _
    refine ⟨_, traitNearbyGenericMap ι c.i (compactification_i_structure g c), hj, hz, ?_⟩
    have e : (traitNearbyModel ι (h ≫ g)).ε ≫ compactificationChartOpen ι g c =
        traitNearbyGenericMap ι c.i (compactification_i_structure g c) ≫
          (traitNearbyModel ι (c.g ≫ g)).ε :=
      ((traitNearbyModelMap ι c.i (compactification_i_structure g c)).comm_ε).symm
    refine (NatIso.isIso_map_iff (leftDerivedUpperStarComp Λ
      (traitNearbyGenericMap ι c.i (compactification_i_structure g c))
      (traitNearbyModel ι (c.g ≫ g)).ε) _).mp ?_
    refine (NatIso.isIso_map_iff (leftDerivedUpperStarCompOfEq Λ e) _).mpr ?_
    have : IsIso (L((compactificationChartOpen ι g c)^*⟦Λ⟧).map
        (compactifiedZeroExtensionToDirectImage ι Λ g c K)) :=
      isIso_leftDerivedUpperStar_map_homEquiv_inv_unit Λ _ K
    exact Functor.map_isIso L(((traitNearbyModel ι (h ≫ g)).ε)^*⟦Λ⟧)
      (L((compactificationChartOpen ι g c)^*⟦Λ⟧).map
        (compactifiedZeroExtensionToDirectImage ι Λ g c K))
  · let V : (traitNearbyModel ι (c.g ≫ g)).generic.Opens := ⟨_, hcl.isOpen_compl⟩
    refine ⟨V, V.ι, inferInstance, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
    refine (NatIso.isIso_map_iff (leftDerivedUpperStarComp Λ V.ι
      (traitNearbyModel ι (c.g ≫ g)).ε) _).mp ?_
    have hdisj := disjoint_range_compactificationChartOpen ι g c V disjoint_compl_right
    have hw : WeaklyEtale (V.ι ≫ (traitNearbyModel ι (c.g ≫ g)).ε) := by
      have := weaklyEtale_traitNearbyModel_ε ι (f₁ := c.g ≫ g)
      infer_instance
    have hs := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ
      (compactificationChartOpen ι g c) _ hdisj K
    have ht := isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_of_disjoint Λ
      (compactificationChartOpen ι g c) _ hdisj K
    exact ⟨⟨ht.to_ _, hs.eq_of_src _ _, ht.eq_of_src _ _⟩⟩

/-- **Laumon, Lemme (2.5.3.2), comparison.** If `h` is proper on the generic fibres over `K^nr`,
the comparison `Ψ_Y(Rḡ_* j_! K) ⟶ Ψ_Y(R(ḡ ∘ j)_* K)` induced by `j_! K ⟶ Rj_* K` is an
isomorphism. -/
theorem isIso_compactifiedNearbyComparison [IsProper (strictChartGenericMap ι (f₂ := g) h rfl)]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι (h ≫ g)))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι (h ≫ g))))) :
    IsIso (compactifiedNearbyComparison ι Λ g c K) := by
  have sq := isPullback_traitNearbyGenericMap ι c.g (rfl : c.g ≫ g = c.g ≫ g)
  have hεY : WeaklyEtale (traitNearbyModel ι g).ε := weaklyEtale_traitNearbyModel_ε ι
  have hεZ : WeaklyEtale (traitNearbyModel ι (c.g ≫ g)).ε := weaklyEtale_traitNearbyModel_ε ι
  have hbc := @isIso_baseChangeMap_of_weaklyEtale Λ _ _ _ _ _ _ _ _ _ _ sq hεY hεZ
  have hZ : IsIso (L(((traitNearbyModel ι (c.g ≫ g)).ε)^*⟦Λ⟧).map
      (compactifiedZeroExtensionToDirectImage ι Λ g c K)) :=
    isIso_leftDerivedUpperStar_map_compactifiedZeroExtensionToDirectImage ι Λ g c K
  have hY : IsIso (L(((traitNearbyModel ι g).ε)^*⟦Λ⟧).map
      (R((compactificationChartProper ι g c)_*⟦Λ⟧).map
        (compactifiedZeroExtensionToDirectImage ι Λ g c K))) :=
    (NatIso.isIso_map_iff (asIso (baseChangeMap Λ sq.toCommSq)) _).mpr
      (@Functor.map_isIso _ _ _ _ _ _
        R((traitNearbyGenericMap ι c.g (rfl : c.g ≫ g = c.g ≫ g))_*⟦Λ⟧) _ hZ)
  have hΨ : IsIso (((traitNearbyModel ι g).nearbyCycles Λ).map
      (R((compactificationChartProper ι g c)_*⟦Λ⟧).map
        (compactifiedZeroExtensionToDirectImage ι Λ g c K))) :=
    Functor.map_isIso (R(((traitNearbyModel ι g).j)_*⟦Λ⟧) ⋙ L(((traitNearbyModel ι g).i)^*⟦Λ⟧))
      (L(((traitNearbyModel ι g).ε)^*⟦Λ⟧).map
        (R((compactificationChartProper ι g c)_*⟦Λ⟧).map
          (compactifiedZeroExtensionToDirectImage ι Λ g c K)))
  rw [compactifiedNearbyComparison, Functor.map_comp]
  infer_instance

end Compactification

end Langlands.Henniart.Laumon
