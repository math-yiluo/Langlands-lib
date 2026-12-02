import Langlands.Correspondence.Laumon.FiniteVanishingStalkReductionStatement
import Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof
import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof
import WeilConjectures.AlgebraicGeometry.BoundedConstructibleDevissage
import Langlands.Tactic.ExactModProofs

/-!
# Finite nearby and vanishing stalks from their two inputs

This module proves `FiniteNearbyVanishingStalkActionReductionStatement`: the finiteness of the
nearby cycles of strict charts at finite levels (`StrictChartNearbyConstructibleStatement`) and
the existence of maps on the vanishing cycles on whose cohomology sheaves an open subgroup of
the inertia group acts trivially at finite levels (`StrictChartVanishingMapsInertiaStatement`)
imply `FiniteNearbyVanishingStalkActionStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Galois

variable {k : Type u} [Field k] [Finite k]

/-- **Continuity from an open subgroup of inertia.** Let `ρ` be a family of endomorphisms of a
finite module satisfying the laws of a left action of `Gal(Ω_s/K)`. If there is an open
subgroup `U` such that every element of `U` fixing `K^nr` acts trivially, then every orbit map
is locally constant. -/
theorem isDiscreteContinuousAction_of_isOpen_subgroup {R : Type*} [Ring R]
    {M : ModuleCat.{u + 1} R} (hM : Finite M)
    (ρ : Gal(endGenericClosure k/endField k) → (M ⟶ M)) (h1 : ρ 1 = 𝟙 M)
    (hmul : ∀ σ τ, ρ (σ * τ) = ρ τ ≫ ρ σ) (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)))
    (hUρ : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup → ρ σ = 𝟙 M) :
    IsDiscreteContinuousAction ρ := by
  have : Finite (Module.End R M) :=
    Finite.of_injective (fun φ : Module.End R M => (φ : M → M)) DFunLike.coe_injective
  have : Finite (Module.End R M)ˣ :=
    Finite.of_injective (fun a : (Module.End R M)ˣ => (a : Module.End R M)) Units.val_injective
  have hker := isOpen_ker_of_forall_mem_fixingSubgroup
    (endMonoidHomOfLaws ρ h1 hmul).toHomUnits U hU
    fun σ hσU hI => (toHomUnits_endMonoidHomOfLaws_eq_one_iff ρ h1 hmul σ).2 (hUρ σ hσU hI)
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
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f))))
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)

/-- The stalk cohomology of a complex on the special fibre is the cohomology of the sections of
its pullback to the point. -/
theorem pointStalkCohomology_eq_pointSectionsCohomology :
    pointStalkCohomology Λ f C x n = pointSectionsCohomology Λ (L((x)^*⟦Λ⟧).obj C) n :=
  rfl

end Stalk

section RationalContinuity

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

/-- **Continuity of the action on a finite stalk cohomology.** If the `n`-th stalk cohomology of
`C` at the lift of a rational point is finite, the maps `act` satisfy the unit and composition
laws of `IsVanishingCyclesAction`, and the elements of an open subgroup `U` fixing `K^nr` act
trivially on it, then the orbit maps of the action on it are locally constant. -/
theorem isDiscreteContinuousAction_homology_rationalPointStalkAction
    (hfin : Finite (pointStalkCohomology Λ f C (rationalStrictChartPoint (f := f) x₀ hx₀) n))
    (h1 : ∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp
        (endStrictRingHom k) = endStrictRingHom k,
      ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
        act 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) e) ≫
          (leftDerivedUpperStarId Λ _).hom.app C)
    (hmul : ∀ (σ σ' : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
      (hσ' : (strictRingGalois σ').comp (endStrictRingHom k) = endStrictRingHom k)
      (hσσ' : (strictRingGalois (σ * σ')).comp (endStrictRingHom k) = endStrictRingHom k),
      ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
          strictChartSpecialGalois f (σ * σ') hσσ',
        act (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (act σ' hσ') ≫ act σ hσ)
    (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)))
    (hUρ : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) =
        𝟙 _) :
    IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ)) :=
  isDiscreteContinuousAction_of_isOpen_subgroup hfin
    (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ))
    (homology_rationalPointStalkAction_one Λ C act x₀ hx₀ n h1)
    (homology_rationalPointStalkAction_mul Λ C act x₀ hx₀ n hmul) U hU hUρ

end RationalContinuity

section Finite

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

/-- **Vanishing cycles of bounded constructible complexes.** If the nearby cycles of the chart
preserve bounded constructible complexes with coefficients in the finite discrete ring `T`, so
do the vanishing cycles: `Φ(K)` is the third vertex of the distinguished triangle
`Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶`, and the bounded constructible complexes form a triangulated
subcategory. -/
theorem boundedConstructible_chartVanishingCycles {k : Type u} [Field k] {A : Type u}
    [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (hΨ : (traitNearbyModel ι f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f))))
    (hK : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (strictChart ι f)) K) :
    boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (strictChartSpecial ι f)) (chartVanishingCycles (Profinite.continuousMapRingObj T) f K) :=
  (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (strictChartSpecial ι f))).ext_of_isTriangulatedClosed₃
    (chartVanishingTriangle (Profinite.continuousMapRingObj T) f K)
    (chosenCoconeTriangle_distinguished _)
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ K hK) (hΨ K hK)

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

set_option maxHeartbeats 400000 in
/-- **Finite vanishing stalks.** If the nearby cycles of the chart preserve bounded
constructible complexes with coefficients in the finite discrete ring `T`, the stalk cohomology
of the vanishing cycles of a bounded constructible `B` at the lift of a rational point is
finite. -/
theorem finite_vanishingStalkCohomology
    (hΨ : (traitNearbyModel (endStrictRingHom k) f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)))
    (hB : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (n : ℤ) :
    Finite (pointStalkCohomology (Profinite.continuousMapRingObj T) f
      (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B)
      (rationalStrictChartPoint (f := f) x₀ hx₀) n) := by
  have hK : boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T)
      (strictChart (endStrictRingHom k) f))
      (strictChartPullback (Profinite.continuousMapRingObj T) (endStrictRingHom k) f B) :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _
      (strictChartProjection (endStrictRingHom k) f) B hB
  have hΦ := boundedConstructible_chartVanishingCycles T f hΨ _ hK
  have hD := boundedConstructible_leftDerivedUpperStar_obj_of_scheme _
    (rationalStrictChartPoint (f := f) x₀ hx₀) _ hΦ
  rw [pointStalkCohomology_eq_pointSectionsCohomology]
  exact finite_pointSectionsCohomology_of_boundedConstructible T
    (isField_strictResidueRing (k := k)) (isSepClosed_strictResidueRing (k := k)) hD n

set_option maxHeartbeats 200000 in
/-- For `σ` fixing `K^nr`, if the endomorphism `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ`
acts trivially on the `n`-th cohomology sheaf of `C`, then `σ` acts trivially on the `n`-th
stalk cohomology of `C` at the lift of a rational point. -/
theorem homology_rationalPointStalkAction_eq_id_of_mem_inertia
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T)
        (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Profinite.continuousMapRingObj T⟧).obj C ⟶ C)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (es : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _) (n : ℤ)
    (h : (DerivedCategory.homologyFunctor _ n).map
      ((leftDerivedUpperStarId (Profinite.continuousMapRingObj T) _).inv.app C ≫
        eqToHom (congrArg (fun g => (L((g)^*⟦Profinite.continuousMapRingObj T⟧)).obj C)
          es.symm) ≫
        act σ (strictRingGalois_comp_endStrictRingHom σ)) = 𝟙 _) :
    (DerivedCategory.homologyFunctor _ n).map
      (rationalPointStalkAction (Profinite.continuousMapRingObj T) C act x₀ hx₀ σ) = 𝟙 _ :=
  (homology_rationalPointStalkAction_eq_of_mem_inertia _ C act x₀ hx₀ n σ hI es).trans
    (pointSectionsCohomologyMap_eq_id T (isField_strictResidueRing (k := k))
      (isSepClosed_strictResidueRing (k := k)) n _
      (homology_leftDerivedUpperStar_map_eq_id _
        (rationalStrictChartPoint (f := f) x₀ hx₀) _ n h))

/-- The elements of an open subgroup `U` fixing `K^nr` act trivially on the `n`-th stalk
cohomology of the vanishing cycles at the lift of a rational point, as soon as they act trivially
on the `n`-th cohomology sheaf `Hⁿ(Φ(B))` through the maps `S.act` (in the form of
`IsVanishingInertiaTrivial`). -/
theorem forall_homology_rationalPointStalkAction_vanishingCycles_eq_id
    (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (n : ℤ) (U : Subgroup Gal(endGenericClosure k/endField k))
    (hUI : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      ∀ e : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _,
      (DerivedCategory.homologyFunctor _ n).map
        ((leftDerivedUpperStarId (Profinite.continuousMapRingObj T) _).inv.app
            (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B) ≫
          eqToHom (congrArg (fun g => (L((g)^*⟦Profinite.continuousMapRingObj T⟧)).obj
            (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B))
              e.symm) ≫
          S.act (Profinite.continuousMapRingObj T) B σ
            (strictRingGalois_comp_endStrictRingHom σ)) = 𝟙 _) :
    ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      (DerivedCategory.homologyFunctor _ n).map
        (rationalPointStalkAction (Profinite.continuousMapRingObj T)
          (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B)
          (S.act (Profinite.continuousMapRingObj T) B) x₀ hx₀ σ) = 𝟙 _ :=
  fun σ hσU hσI =>
    homology_rationalPointStalkAction_eq_id_of_mem_inertia T f
      (vanishingCycles (Profinite.continuousMapRingObj T) (ι := endStrictRingHom k) f B)
      (S.act (Profinite.continuousMapRingObj T) B) x₀ hx₀ σ hσI
      (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hσI
        (strictRingGalois_comp_endStrictRingHom σ)) n
      (hUI σ hσU hσI (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hσI
        (strictRingGalois_comp_endStrictRingHom σ)))

end Finite

section Laws

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (φ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶
      vanishingCycles Λ f B)

/-- The composition law of `IsVanishingCyclesAction` as a separate statement. It is the third
clause of `IsVanishingCyclesAction` elaborated afresh, and differs from that clause only in
proofs; `exact_mod_proofs` passes from one to the other. -/
theorem IsVanishingCyclesAction.mul_law (hA : IsVanishingCyclesAction Λ f B φ) :
    ∀ (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
      (hσ' : (strictRingGalois σ').comp ι = ι)
      (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι),
      ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
          strictChartSpecialGalois f (σ * σ') hσσ',
        φ (σ * σ') hσσ' = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (φ σ' hσ') ≫ φ σ hσ := by
  intro σ σ' hσ hσ' hσσ'
  obtain ⟨e, he⟩ := hA.2.2 σ σ' hσ hσ' hσσ'
  exact ⟨e, by exact_mod_proofs he⟩

end Laws

section Continuity

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (φ : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
        (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ)

omit [Finite k] in
/-- The unit law of `IsVanishingCyclesAction`, in the form used by
`isDiscreteContinuousAction_homology_rationalPointStalkAction`. -/
theorem IsVanishingCyclesAction.unit_law (hA : IsVanishingCyclesAction Λ f B φ) :
    ∀ h1 : (strictRingGalois (1 : Gal(endGenericClosure k/endField k))).comp
        (endStrictRingHom k) = endStrictRingHom k,
      ∃ e : strictChartSpecialGalois f (1 : Gal(endGenericClosure k/endField k)) h1 = 𝟙 _,
        φ 1 h1 = eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj
          (vanishingCycles Λ (ι := endStrictRingHom k) f B)) e) ≫
          (leftDerivedUpperStarId Λ _).hom.app (vanishingCycles Λ (ι := endStrictRingHom k) f B) :=
  hA.2.1


/-- **Continuity on a finite vanishing stalk.** For maps `φ` on the vanishing cycles satisfying
the laws of `IsVanishingCyclesAction`, if the `n`-th stalk cohomology of `Φ(B)` at the lift of
a rational point is finite and the elements of an open subgroup `U` fixing `K^nr` act trivially
on it, then the orbit maps of the action on it are locally constant. -/
theorem finite_and_isDiscreteContinuousAction_of_isVanishingCyclesAction
    (hA : IsVanishingCyclesAction Λ f B φ)
    (hfin : Finite (pointStalkCohomology Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f B)
      (rationalStrictChartPoint (f := f) x₀ hx₀) n))
    (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)))
    (hUρ : ∀ σ ∈ U, σ ∈ (endUnramifiedField k).fixingSubgroup →
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ
        (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ σ) = 𝟙 _) :
    Finite (pointStalkCohomology Λ f (vanishingCycles Λ (ι := endStrictRingHom k) f B)
      (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
    IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ
        (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ σ)) :=
  ⟨hfin, isDiscreteContinuousAction_homology_rationalPointStalkAction Λ
    (vanishingCycles Λ (ι := endStrictRingHom k) f B) φ x₀ hx₀ n hfin hA.unit_law
    hA.mul_law U hU hUρ⟩

end Continuity

/-- **Continuous finite vanishing stalks.** If the nearby cycles of the chart preserve bounded
constructible complexes at finite levels, then for maps `S` on the vanishing cycles whose
action satisfies the laws of `IsVanishingCyclesAction` and on whose cohomology sheaves an open
subgroup of the inertia group acts trivially at finite levels, the action of `S` on the stalks
at finite levels is continuous (`IsFiniteVanishingStalkContinuous`). -/
theorem isFiniteVanishingStalkContinuous_of {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of (endRing k)))
    (hΨ : ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
      [DiscreteTopology T] [Finite T], IsUnit (ringChar k : T) →
      (traitNearbyModel (endStrictRingHom k) f).PreservesBoundedConstructible
        (Profinite.continuousMapRingObj T))
    (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (hA : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))),
      IsVanishingCyclesAction Λ f B (S.act Λ B))
    (hI : IsFiniteVanishingInertiaTrivial S) : IsFiniteVanishingStalkContinuous S :=
  fun T _ _ _ _ _ hT B hB x₀ hx₀ n =>
    Exists.elim (hI T hT B hB n) fun U hU =>
      finite_and_isDiscreteContinuousAction_of_isVanishingCyclesAction
        (Profinite.continuousMapRingObj T) B (S.act (Profinite.continuousMapRingObj T) B)
        x₀ hx₀ n (hA (Profinite.continuousMapRingObj T) B)
        (finite_vanishingStalkCohomology T f (hΨ T hT) B hB x₀ hx₀ n) U hU.1
        (forall_homology_rationalPointStalkAction_vanishingCycles_eq_id T f S B x₀ hx₀ n U hU.2)

section System

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- **Completing maps to a system.** Functorial, equivariant and coefficient-compatible maps
`S` on the vanishing cycles extend to a compatible system with the same action: replace the
generic-fibre comparison of `S` by the third component of a morphism from the chosen vanishing
triangle to the algebraic one that is the identity on `Li^* K` and the generic-fibre comparison
`Ψ(K) ⟶ Ψ_a(K)` on the nearby cycles. -/
theorem VanishingCyclesMaps.exists_isSystem_act_eq (S : VanishingCyclesMaps ι f)
    (hF : S.IsFunctorial) (hE : S.IsEquivariant) (hC : S.IsCoefficientCompatible) :
    ∃ S' : VanishingCyclesMaps ι f, S'.IsSystem ∧ S'.act = S.act := by
  have hNG := nearbyGenericFibreComparison_spec.{u}
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (((hNG k).2 Λ A ι X f).2.2.1 K)
  let S' : VanishingCyclesMaps ι f :=
    { map := S.map
      act := S.act
      coeff := S.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF' : S'.IsFunctorial := hF
  have hE' : S'.IsEquivariant := hE
  have hC' : S'.IsCoefficientCompatible := hC
  exact ⟨S', ⟨hF', hE', hC', VanishingCyclesMaps.isGenericCompatible_of hNG S' hF' hE' hC'
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩, rfl⟩

end System

/-- `IsFiniteVanishingInertiaTrivial` depends only on the action of the maps. -/
theorem IsFiniteVanishingInertiaTrivial.of_act_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of (endRing k))} {S S' : VanishingCyclesMaps (endStrictRingHom k) f}
    (h : S'.act = S.act) (hI : IsFiniteVanishingInertiaTrivial S) :
    IsFiniteVanishingInertiaTrivial S' := by
  obtain ⟨map, act, coeff, generic⟩ := S
  obtain ⟨map', act', coeff', generic'⟩ := S'
  obtain rfl : act' = act := h
  exact hI

/-- The finiteness of the nearby cycles of strict charts at finite levels, for a chart over
`Spec R`. -/
theorem preservesBoundedConstructible_of_strictChartNearbyConstructible
    (hP : StrictChartNearbyConstructibleStatement.{u}) {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) [LocallyOfFiniteType f] [QuasiCompact f]
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (hT : IsUnit (ringChar k : T)) :
    (traitNearbyModel (endStrictRingHom k) f).PreservesBoundedConstructible
      (Profinite.continuousMapRingObj T) :=
  hP k (endRing k) (endStrictRingHom k) X f T hT

/-- **The finite nearby and vanishing stalks from their two inputs.**
`StrictChartNearbyConstructibleStatement` and `StrictChartVanishingMapsInertiaStatement` imply
`FiniteNearbyVanishingStalkActionStatement`. -/
theorem finiteNearbyVanishingStalkActionReduction :
    FiniteNearbyVanishingStalkActionReductionStatement.{u} := by
  intro hP hV k _ _ X f _ _
  refine ⟨finiteNearbyStalkActionReduction hP k X f, ?_⟩
  obtain ⟨S, hF, hE, hC, hI⟩ := hV k X f
  obtain ⟨S', hS', hact⟩ := VanishingCyclesMaps.exists_isSystem_act_eq S hF hE hC
  exact ⟨S', hS', isFiniteVanishingStalkContinuous_of f
    (preservesBoundedConstructible_of_strictChartNearbyConstructible hP f) S' hS'.2.1.1
    (hI.of_act_eq hact)⟩

end Langlands.Henniart.Laumon
