import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure

/-!
# Fibre squares of the maps of strict charts

For a morphism `u : X₁ ⟶ X₂` with `u ≫ f₂ = f₁` over `Spec A`, the map of strict charts
`strictChartMap ι u hu : X₁^nr ⟶ X₂^nr` is the base change of `u`
(`isPullback_strictChartMap`). This module proves that the induced maps of the generic fibres
over `K^nr`, of the special fibres and of the geometric generic fibres over `Ω_s` are base changes
of `strictChartMap ι u hu` too: the squares they form with the inclusions of the fibres into the
charts are Cartesian. Properties stable under base change therefore pass from `u` to the maps of
charts and of fibres.

For the strict trait `S^nr = Spec R^nr`, `R^nr = endStrictRing k`, it proves that the field
`K^nr = endUnramifiedField k` is the localization of `R^nr` away from the uniformizer, so that the
generic point `Spec K^nr ⟶ S^nr` is an open immersion, and that `Spec Ω_s ⟶ Spec K^nr` is weakly
étale. Hence the inclusion `ε` of the geometric generic fibre of a strict chart is weakly étale.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

section Trait

variable (k)

/-- The `R^nr`-algebra structure of `K^nr` given by the inclusion `endStrictRing k ⊆ K^nr`. -/
@[reducible] def strictUnramifiedAlgebra : Algebra (endStrictRing k) (endUnramifiedField k) :=
  (endStrictRing k).subtype.toAlgebra

/-- An element `z` of `K^nr` with `t ^ N * z ∈ R^nr` is the fraction `(t ^ N * z) / t ^ N`. -/
theorem exists_mul_algebraMap_eq_of_pow_mul_mem (z : endUnramifiedField k) (N : ℕ)
    (hN : (strictUniformizer k : endUnramifiedField k) ^ N * z ∈ endStrictRing k) :
    letI := strictUnramifiedAlgebra k
    ∃ x : endStrictRing k × Submonoid.powers (strictUniformizer k),
      z * algebraMap (endStrictRing k) (endUnramifiedField k) x.2 =
        algebraMap (endStrictRing k) (endUnramifiedField k) x.1 := by
  let := strictUnramifiedAlgebra k
  refine ⟨(⟨_, hN⟩, ⟨_, pow_mem (Submonoid.mem_powers (strictUniformizer k)) N⟩), ?_⟩
  change z * ((strictUniformizer k ^ N : endStrictRing k) : endUnramifiedField k) =
    (strictUniformizer k : endUnramifiedField k) ^ N * z
  rw [SubmonoidClass.coe_pow]
  exact mul_comm _ _

/-- `K^nr` is the localization of `R^nr` away from the uniformizer `t`. -/
theorem isLocalization_away_strictUniformizer :
    letI := strictUnramifiedAlgebra k
    IsLocalization.Away (strictUniformizer k) (endUnramifiedField k) := by
  let := strictUnramifiedAlgebra k
  exact
    { map_units := by
        rintro ⟨_, n, rfl⟩
        refine IsUnit.mk0 _ ?_
        rw [map_pow]
        exact pow_ne_zero _ (strictUniformizer_coe_ne_zero k)
      surj := fun z => (pow_mul_mem_endStrictRing k z).elim fun N hN =>
        exists_mul_algebraMap_eq_of_pow_mul_mem k z N hN
      exists_of_eq := fun {x y} h => by
        have hxy : x = y := Subtype.ext h
        subst hxy
        exact ⟨1, rfl⟩ }

/-- The generic point `Spec K^nr ⟶ S^nr` of the strict trait is an open immersion. -/
instance isOpenImmersion_strictTraitGenericPoint : IsOpenImmersion (strictTraitGenericPoint k) := by
  let := strictUnramifiedAlgebra k
  have := isLocalization_away_strictUniformizer k
  exact IsOpenImmersion.of_isLocalization (strictUniformizer k)

/-- `Ω_s` is separable over `K^nr`. -/
theorem isSeparable_unramifiedGenericClosure :
    Algebra.IsSeparable (endUnramifiedField k) (endGenericClosure k) :=
  IntermediateField.isSeparable_tower_top (F := endField k) (endUnramifiedField k)

/-- `Spec Ω_s ⟶ Spec K^nr` is weakly étale. -/
instance weaklyEtale_unramifiedGenericClosure :
    WeaklyEtale (Spec.map (CommRingCat.ofHom
      (algebraMap (endUnramifiedField k) (endGenericClosure k)))) := by
  have := isSeparable_unramifiedGenericClosure k
  have : Algebra.IndEtale (endUnramifiedField k) (endGenericClosure k) :=
    Algebra.IndEtale.of_isSeparable _ _
  infer_instance

end Trait

section ChartSquares

variable {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ X₃ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  {f₃ : X₃ ⟶ Spec (.of A)} (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The generic fibre of `X₁^nr` over `K^nr` is the base change of that of `X₂^nr` along the
chart map. -/
theorem isPullback_strictChartGenericMap :
    IsPullback (pullback.fst (strictChartStructure ι f₁) (strictTraitGenericPoint k))
      (strictChartGenericMap ι u hu) (strictChartMap ι u hu)
      (pullback.fst (strictChartStructure ι f₂) (strictTraitGenericPoint k)) := by
  have s : IsPullback (strictChartGenericMap ι u hu ≫ strictChartGenericPoint ι f₂)
      (pullback.fst (strictChartStructure ι f₁) (strictTraitGenericPoint k))
      (strictTraitGenericPoint k) (strictChartMap ι u hu ≫ strictChartStructure ι f₂) := by
    rw [strictChartGenericMap_point, strictChartMap_structure]
    exact (IsPullback.of_hasPullback _ _).flip
  exact (IsPullback.of_right s (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (strictChartStructure ι f₂) (strictTraitGenericPoint k)).flip).flip

/-- The map of special fibres commutes with the projections to the special point. -/
theorem strictChartSpecialMap_point :
    strictChartSpecialMap ι u hu ≫ pullback.snd (strictChartStructure ι f₂)
        (strictTraitSpecialPoint k) =
      pullback.snd (strictChartStructure ι f₁) (strictTraitSpecialPoint k) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The special fibre of `X₁^nr` is the base change of that of `X₂^nr` along the chart map. -/
theorem isPullback_strictChartSpecialMap :
    IsPullback (traitNearbyModel ι f₁).i (strictChartSpecialMap ι u hu) (strictChartMap ι u hu)
      (traitNearbyModel ι f₂).i := by
  have s : IsPullback (strictChartSpecialMap ι u hu ≫
        pullback.snd (strictChartStructure ι f₂) (strictTraitSpecialPoint k))
      (pullback.fst (strictChartStructure ι f₁) (strictTraitSpecialPoint k))
      (strictTraitSpecialPoint k) (strictChartMap ι u hu ≫ strictChartStructure ι f₂) := by
    rw [strictChartSpecialMap_point, strictChartMap_structure]
    exact (IsPullback.of_hasPullback _ _).flip
  exact (IsPullback.of_right s (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (strictChartStructure ι f₂) (strictTraitSpecialPoint k)).flip).flip

/-- The map of geometric generic fibres commutes with the projections to `Spec Ω_s`. -/
theorem traitNearbyGenericMap_snd :
    traitNearbyGenericMap ι u hu ≫ pullback.snd (strictChartGenericPoint ι f₂)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) =
      pullback.snd (strictChartGenericPoint ι f₁)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The geometric generic fibre of `X₁^nr` is the base change of that of `X₂^nr` along the map
of generic fibres. -/
theorem isPullback_traitNearbyGenericMap_fst :
    IsPullback (pullback.fst (strictChartGenericPoint ι f₁)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
      (traitNearbyGenericMap ι u hu) (strictChartGenericMap ι u hu)
      (pullback.fst (strictChartGenericPoint ι f₂)
        (Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k))))) := by
  have s : IsPullback (traitNearbyGenericMap ι u hu ≫ pullback.snd (strictChartGenericPoint ι f₂)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
      (pullback.fst (strictChartGenericPoint ι f₁)
        (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))
      (strictChartGenericMap ι u hu ≫ strictChartGenericPoint ι f₂) := by
    rw [traitNearbyGenericMap_snd, strictChartGenericMap_point]
    exact (IsPullback.of_hasPullback _ _).flip
  exact (IsPullback.of_right s (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (strictChartGenericPoint ι f₂) _).flip).flip

/-- The geometric generic fibre of `X₁^nr` is the base change of that of `X₂^nr` along the chart
map: the square of `ε` and the maps of charts and of geometric generic fibres is Cartesian. -/
theorem isPullback_traitNearbyGenericMap :
    IsPullback (traitNearbyModel ι f₁).ε (traitNearbyGenericMap ι u hu) (strictChartMap ι u hu)
      (traitNearbyModel ι f₂).ε :=
  ((isPullback_traitNearbyGenericMap_fst ι u hu).flip.paste_vert
    (isPullback_strictChartGenericMap ι u hu).flip).flip

/-- The inclusion `ε` of the geometric generic fibre into the chart is weakly étale. -/
instance weaklyEtale_traitNearbyModel_ε : WeaklyEtale (traitNearbyModel ι f₁).ε := by
  change WeaklyEtale (pullback.fst _ _ ≫ pullback.fst _ _)
  infer_instance

/-- The map of generic fibres of an open immersion is an open immersion. -/
instance isOpenImmersion_strictChartGenericMap [IsOpenImmersion u] :
    IsOpenImmersion (strictChartGenericMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_strictChartGenericMap ι u hu) inferInstance

/-- The map of geometric generic fibres of an open immersion is an open immersion. -/
instance isOpenImmersion_traitNearbyGenericMap [IsOpenImmersion u] :
    IsOpenImmersion (traitNearbyGenericMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_traitNearbyGenericMap ι u hu) inferInstance

/-- The chart map of a proper morphism is proper. -/
instance isProper_strictChartMap [IsProper u] : IsProper (strictChartMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_strictChartMap ι u hu).flip
    inferInstance

/-- The chart map of a separated morphism is separated. -/
instance isSeparated_strictChartMap [IsSeparated u] : IsSeparated (strictChartMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_strictChartMap ι u hu).flip
    inferInstance

/-- The map of generic fibres of a separated morphism is separated. -/
instance isSeparated_strictChartGenericMap [IsSeparated u] :
    IsSeparated (strictChartGenericMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsSeparated)
    (isPullback_strictChartGenericMap ι u hu) inferInstance

/-- If the map of generic fibres over `K^nr` is proper, so is the map of geometric generic
fibres. -/
theorem isProper_traitNearbyGenericMap [IsProper (strictChartGenericMap ι u hu)] :
    IsProper (traitNearbyGenericMap ι u hu) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_traitNearbyGenericMap_fst ι u hu) inferInstance

/-- Chart maps compose. -/
theorem strictChartMap_comp (v : X₂ ⟶ X₃) (hv : v ≫ f₃ = f₂) :
    strictChartMap ι u hu ≫ strictChartMap ι v hv =
      strictChartMap ι (u ≫ v) (by rw [Category.assoc, hv, hu]) := by
  apply pullback.hom_ext <;> simp [strictChartMap]

/-- Maps of generic fibres compose. -/
theorem strictChartGenericMap_comp (v : X₂ ⟶ X₃) (hv : v ≫ f₃ = f₂) :
    strictChartGenericMap ι u hu ≫ strictChartGenericMap ι v hv =
      strictChartGenericMap ι (u ≫ v) (by rw [Category.assoc, hv, hu]) := by
  apply pullback.hom_ext
  · simp only [strictChartGenericMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [strictChartMap_comp]
  · simp [strictChartGenericMap]

/-- The map of generic fibres depends only on the morphism `u`, not on the proof of
`u ≫ f₂ = f₁`. -/
theorem strictChartGenericMap_eq_of_eq {u' : X₁ ⟶ X₂} (hu' : u' ≫ f₂ = f₁) (e : u = u') :
    strictChartGenericMap ι u hu = strictChartGenericMap ι u' hu' := by
  subst e
  rfl

end ChartSquares

end Langlands.Henniart.Laumon
