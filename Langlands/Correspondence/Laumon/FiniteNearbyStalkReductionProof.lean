import Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.NearbyCyclesRationalGaloisProof

/-!
# Finite nearby stalks with a continuous action from the finiteness of nearby cycles

This module proves `FiniteNearbyStalkActionReductionStatement`: the finiteness of the nearby
cycles of strict charts at finite levels (`StrictChartNearbyConstructibleStatement`) implies
`FiniteNearbyStalkActionStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Action

variable {G : Type u} [Group G] {R : Type*} [Ring R] {M : ModuleCat.{u + 1} R}
  (ρ : G → (M ⟶ M)) (h1 : ρ 1 = 𝟙 M) (hmul : ∀ σ τ, ρ (σ * τ) = ρ τ ≫ ρ σ)

/-- A family of endomorphisms of a module satisfying the unit and composition laws of a left
action, as a monoid homomorphism into the linear endomorphisms. -/
def endMonoidHomOfLaws : G →* Module.End R M where
  toFun σ := (ρ σ).hom
  map_one' := by rw [h1, ModuleCat.hom_id]; rfl
  map_mul' σ τ := by rw [hmul, ModuleCat.hom_comp]; rfl

/-- An element acts trivially exactly when its image in the units of the linear endomorphisms is
the identity. -/
theorem toHomUnits_endMonoidHomOfLaws_eq_one_iff (σ : G) :
    (endMonoidHomOfLaws ρ h1 hmul).toHomUnits σ = 1 ↔ ρ σ = 𝟙 M := by
  rw [← Units.val_eq_one, MonoidHom.coe_toHomUnits]
  change (ρ σ).hom = 1 ↔ _
  constructor
  · intro h
    exact ModuleCat.hom_ext (h.trans ModuleCat.hom_id.symm)
  · intro h
    rw [h, ModuleCat.hom_id]
    rfl

include h1 hmul in
/-- **Continuity from an open kernel.** For a family of endomorphisms satisfying the laws of a
left action of a topological group, if the set of elements acting trivially is open, then every
orbit map is locally constant. -/
theorem isDiscreteContinuousAction_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G]
    (hker : IsOpen {σ | ρ σ = 𝟙 M}) : IsDiscreteContinuousAction ρ := by
  intro v w
  refine isOpen_iff_mem_nhds.2 fun σ₀ hσ₀ => ?_
  have h1' : (1 : G) ∈ {σ | ρ σ = 𝟙 M} := h1
  have h0 : {σ | ρ σ = 𝟙 M} ∈ 𝓝 (σ₀⁻¹ * σ₀) := by
    rw [inv_mul_cancel]
    exact hker.mem_nhds h1'
  have hmem : (fun g => σ₀⁻¹ * g) ⁻¹' {σ | ρ σ = 𝟙 M} ∈ 𝓝 σ₀ :=
    (continuous_const.mul continuous_id :
      Continuous fun g : G => σ₀⁻¹ * g).continuousAt.preimage_mem_nhds h0
  filter_upwards [hmem] with g hg
  have hg' : ρ (σ₀⁻¹ * g) = 𝟙 M := hg
  have hρ : ρ g = ρ σ₀ := by
    have h := hmul σ₀ (σ₀⁻¹ * g)
    rwa [mul_inv_cancel_left, hg', Category.id_comp] at h
  change (ρ g).hom v = w
  rw [hρ]
  exact hσ₀

end Action

section Galois

variable {k : Type u} [Field k] [Finite k]

/-- **Continuity from a finite set fixed by inertia.** Let `ρ` be a family of endomorphisms of a
finite module satisfying the laws of a left action of `Gal(Ω_s/K)`. If there is a finite set `S`
such that every element of the inertia group fixing `S` acts trivially, then every orbit map is
locally constant. -/
theorem isDiscreteContinuousAction_of_forall_fixing_finset {R : Type*} [Ring R]
    {M : ModuleCat.{u + 1} R} (hM : Finite M)
    (ρ : Gal(endGenericClosure k/endField k) → (M ⟶ M)) (h1 : ρ 1 = 𝟙 M)
    (hmul : ∀ σ τ, ρ (σ * τ) = ρ τ ≫ ρ σ) (S : Finset (endGenericClosure k))
    (hS : ∀ σ : Gal(endGenericClosure k/endField k),
      σ ∈ (endUnramifiedField k).fixingSubgroup → (∀ s ∈ S, σ s = s) → ρ σ = 𝟙 M) :
    IsDiscreteContinuousAction ρ := by
  have : Finite (Module.End R M) :=
    Finite.of_injective (fun φ : Module.End R M => (φ : M → M)) DFunLike.coe_injective
  have : Finite (Module.End R M)ˣ :=
    Finite.of_injective (fun a : (Module.End R M)ˣ => (a : Module.End R M)) Units.val_injective
  have hker := isOpen_ker_of_forall_fixing_finset (endMonoidHomOfLaws ρ h1 hmul).toHomUnits S
    fun σ hI hσ => (toHomUnits_endMonoidHomOfLaws_eq_one_iff ρ h1 hmul σ).2 (hS σ hI hσ)
  have hset : {σ | ρ σ = 𝟙 M} =
      ((endMonoidHomOfLaws ρ h1 hmul).toHomUnits.ker : Set Gal(endGenericClosure k/endField k)) :=
    Set.ext fun σ => (MonoidHom.mem_ker.trans
      (toHomUnits_endMonoidHomOfLaws_eq_one_iff ρ h1 hmul σ)).symm
  refine isDiscreteContinuousAction_of_isOpen ρ h1 hmul ?_
  rw [hset]
  exact hker

end Galois

section Stalk

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

/-- The identity of the Galois group acts trivially on the stalk cohomology. -/
theorem homology_rationalNearbyStalkAction_one :
    (DerivedCategory.homologyFunctor _ n).map
      (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ 1) = 𝟙 _ :=
  (congrArg (DerivedCategory.homologyFunctor _ n).map
    (rationalNearbyStalkGalois Λ k X f B x₀ hx₀).1).trans
    ((DerivedCategory.homologyFunctor _ n).map_id _)

/-- The action on the stalk cohomology satisfies the composition law of a left action. -/
theorem homology_rationalNearbyStalkAction_mul (σ τ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ n).map
      (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ (σ * τ)) =
      (DerivedCategory.homologyFunctor _ n).map
          (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ τ) ≫
        (DerivedCategory.homologyFunctor _ n).map
          (rationalNearbyStalkAction (f := f) Λ B x₀ hx₀ σ) :=
  (congrArg (DerivedCategory.homologyFunctor _ n).map
    ((rationalNearbyStalkGalois Λ k X f B x₀ hx₀).2 σ τ)).trans
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _)

/-- The stalk cohomology is the cohomology of the sections of the stalk complex. -/
theorem nearbyStalkCohomology_eq_pointSectionsCohomology :
    nearbyStalkCohomology Λ (ι := endStrictRingHom k) f B
        (rationalStrictChartPoint (f := f) x₀ hx₀) n =
      pointSectionsCohomology Λ
        (arithmeticNearbyStalk (ι := endStrictRingHom k) (f := f) Λ B
          (rationalStrictChartPoint (f := f) x₀ hx₀)) n :=
  rfl

end Stalk

section Finite

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

set_option maxHeartbeats 400000 in
/-- **Finite stalks.** If the nearby cycles of the chart preserve bounded constructible
complexes with coefficients in the finite discrete ring `T`, the stalk cohomology of the nearby
cycles of a bounded constructible `B` at the lift of a rational point is finite. -/
theorem finite_nearbyStalkCohomology
    (hΨ : (traitNearbyModel (endStrictRingHom k) f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)))
    (hB : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (n : ℤ) :
    Finite (nearbyStalkCohomology (Profinite.continuousMapRingObj T)
      (ι := endStrictRingHom k) f B (rationalStrictChartPoint (f := f) x₀ hx₀) n) := by
  have hD : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (Spec (.of (strictResidueRing k))))
      (arithmeticNearbyStalk (ι := endStrictRingHom k) (f := f)
        (Profinite.continuousMapRingObj T) B (rationalStrictChartPoint (f := f) x₀ hx₀)) :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
      (hΨ _ (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ B hB))
  rw [nearbyStalkCohomology_eq_pointSectionsCohomology]
  exact finite_pointSectionsCohomology_of_boundedConstructible T
    (isField_strictResidueRing (k := k)) (isSepClosed_strictResidueRing (k := k)) hD n

end Finite

section Instances

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The generic point `Spec K^nr ⟶ S^nr` of the strict target trait is quasi-compact, being a
morphism of affine schemes. -/
theorem quasiCompact_strictTraitGenericPoint : QuasiCompact (strictTraitGenericPoint k) :=
  have : QuasiSeparatedSpace (endStrictTrait k) := quasiSeparatedSpace_of_isAffine _
  quasiCompact_of_compactSpace _

/-- The generic point `Spec K^nr ⟶ S^nr` of the strict target trait is quasi-separated, its
source being affine. -/
theorem quasiSeparated_strictTraitGenericPoint : QuasiSeparated (strictTraitGenericPoint k) :=
  QuasiSeparated.of_quasiSeparatedSpace _

/-- The inclusion of the generic fibre of the strict chart is quasi-compact: it is the base
change of the affine morphism `Spec K^nr ⟶ S^nr`. -/
theorem quasiCompact_strictChartModel_j : QuasiCompact (strictChartModel ι f).j :=
  quasiCompact_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitGenericPoint k)).flip
    (quasiCompact_strictTraitGenericPoint (k := k))

/-- The inclusion of the generic fibre of the strict chart is quasi-separated: it is the base
change of the affine morphism `Spec K^nr ⟶ S^nr`. -/
theorem quasiSeparated_strictChartModel_j : QuasiSeparated (strictChartModel ι f).j :=
  quasiSeparated_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitGenericPoint k)).flip
    (quasiSeparated_strictTraitGenericPoint (k := k))

/-- The structure map of the strict chart of a quasi-compact chart is quasi-compact. -/
theorem quasiCompact_strictChartStructure [hf : QuasiCompact f] :
    QuasiCompact (strictChartStructure ι f) :=
  quasiCompact_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ι))) hf

/-- The structure map of the strict chart of a chart locally of finite type is locally of finite
type. -/
theorem locallyOfFiniteType_strictChartStructure [hf : LocallyOfFiniteType f] :
    LocallyOfFiniteType (strictChartStructure ι f) :=
  locallyOfFiniteType_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ι))) hf

/-- The special fibre of a quasi-compact strict chart is quasi-compact. -/
theorem compactSpace_strictChartSpecial (hf : QuasiCompact (strictChartStructure ι f)) :
    CompactSpace (strictChartSpecial ι f) :=
  have : QuasiCompact (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    quasiCompact_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitSpecialPoint k)) hf
  QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))

/-- The residue ring `R^nr/(t)` of the strict target trait is noetherian. -/
theorem isNoetherianRing_strictResidueRing : IsNoetherianRing (strictResidueRing k) :=
  inferInstance

/-- The special fibre of a strict chart locally of finite type is quasi-separated: it is locally
of finite type over the field `R^nr/(t)`, hence locally noetherian. -/
theorem quasiSeparatedSpace_strictChartSpecial
    (hf : LocallyOfFiniteType (strictChartStructure ι f)) :
    QuasiSeparatedSpace (strictChartSpecial ι f) := by
  have := isNoetherianRing_strictResidueRing (k := k)
  have : IsLocallyNoetherian (Spec (.of (strictResidueRing k))) := inferInstance
  have : LocallyOfFiniteType
      (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    locallyOfFiniteType_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitSpecialPoint k)) hf
  have : IsLocallyNoetherian (strictChartSpecial ι f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (strictChartStructure ι f)
      (strictTraitSpecialPoint k))
  exact IsLocallyNoetherian.quasiSeparatedSpace

end Instances

set_option maxHeartbeats 400000 in
/-- **The finite nearby stalks from the finiteness of nearby cycles.**
`StrictChartNearbyConstructibleStatement` implies `FiniteNearbyStalkActionStatement`. -/
theorem finiteNearbyStalkActionReduction : FiniteNearbyStalkActionReductionStatement.{u} := by
  intro hP k _ _ X f _ _ T _ _ _ _ _ hT B hB x₀ hx₀ n
  have hΨ := hP k (endRing k) (endStrictRingHom k) X f T hT
  have := quasiCompact_strictChartModel_j (endStrictRingHom k) f
  have := quasiSeparated_strictChartModel_j (endStrictRingHom k) f
  have hqc := quasiCompact_strictChartStructure (endStrictRingHom k) f
  have hlft := locallyOfFiniteType_strictChartStructure (endStrictRingHom k) f
  have := compactSpace_strictChartSpecial (endStrictRingHom k) f hqc
  have := quasiSeparatedSpace_strictChartSpecial (endStrictRingHom k) f hlft
  have hfin := finite_nearbyStalkCohomology f T hΨ B hB x₀ hx₀ n
  refine ⟨hfin, ?_⟩
  obtain ⟨S, hS⟩ :=
    exists_finset_forall_homology_rationalNearbyStalkAction_eq_id T hΨ B hB x₀ hx₀ n
  refine isDiscreteContinuousAction_of_forall_fixing_finset hfin _ ?_ ?_ S hS
  · exact homology_rationalNearbyStalkAction_one _ B x₀ hx₀ n
  · exact homology_rationalNearbyStalkAction_mul _ B x₀ hx₀ n

end Langlands.Henniart.Laumon
