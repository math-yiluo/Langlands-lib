import Langlands.Geometry.Perverse.OpenRestriction
import Langlands.Geometry.Perverse.ImmersionSupportProof
import Langlands.Geometry.Perverse.TStructureProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # The middle bounds under restriction to an open -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

private theorem stable [TopologicalSpace.NoetherianSpace X]
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (K : ProEtale.BoundedConstructible (ProEtale.condensedRingObj Λ U)) :
    ProEtale.boundedConstructible (ProEtale.condensedRingObj Λ X)
      (D((j)_!open⟦Λ⟧).obj K.obj) := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := (ProEtale.mem_boundedConstructible_iff _ K.obj).1 K.property
  refine (ProEtale.mem_boundedConstructible_iff _ _).2 ⟨⟨a, b, fun i hi ↦ ?_⟩, fun n ↦ ?_⟩
  · exact ((j)_!open⟦Λ⟧.map_isZero (hab i hi)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso _ i).app K.obj).symm
  · exact (isConstructibleModuleObject_openImmersionLowerShriek_obj Λ j _ (hc n)).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso _ n).app K.obj)

/-- The levelwise construction needs only the topological Noetherian hypothesis. -/
theorem openExtensionStable [TopologicalSpace.NoetherianSpace X] : OpenExtensionStable ℓ j :=
  stable j (Profinite.padicAlgClRingObj ℓ)

variable (h : OpenExtensionStable ℓ j)

set_option maxHeartbeats 800000 in
/-- Full faithfulness descends along the full subcategory inclusions. -/
def fullyFaithfulExtendByZero : (extendByZero ℓ j h).FullyFaithful := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  have : IsIso (derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j).unit :=
    Adjunction.isIso_mapDerivedCategoryAdjunction_unit _
  exact Functor.FullyFaithful.ofCompFaithful (G := (ProEtale.boundedConstructible _).ι)
    (((ObjectProperty.fullyFaithfulι _).comp
      (derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j).fullyFaithfulLOfIsIsoUnit).ofIso
        (Iso.refl _))

instance isIso_extendPull_unit : IsIso (extendPull ℓ j h).unit :=
  have := (fullyFaithfulExtendByZero ℓ j h).full
  have := (fullyFaithfulExtendByZero ℓ j h).faithful
  inferInstance

variable {k : Type u} [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]

include a in
set_option maxHeartbeats 1000000 in
/-- Test the support on the open and its reduced closed complement. -/
theorem le_extendByZero (K : Db ℓ U) (n : ℤ) (hK : le ℓ U n K) :
    le ℓ X n ((extendByZero ℓ j h).obj K) := by
  let I := Scheme.IdealSheafData.vanishingIdeal j.opensRange.compl
  let i := I.subschemeι
  have hc : Set.range i.base = (Set.range j.base)ᶜ := by
    rw [show i = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hcover : ∀ x : X, x ∈ Set.range j.base ∨ x ∈ Set.range i.base := by
    rw [hc]
    exact fun x ↦ Classical.em _
  apply (le_iff_of_cover ℓ j a i hcover _ n).mpr
  refine ⟨(le ℓ U n).prop_of_iso (asIso ((extendPull ℓ j h).unit.app K)) hK, ?_⟩
  have hd : Disjoint (Set.range j.base) (Set.range i.base) := hc.symm ▸ disjoint_compl_right
  have hz := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint
    (Profinite.padicAlgClRingObj ℓ) j i hd K.obj
  intro x q hq
  exact False.elim (hq ((ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ I.subscheme x).map_isZero
    ((DerivedCategory.homologyFunctor _ q).map_isZero hz)))

include a h in
/-- Right orthogonality is preserved by restriction to an open. -/
theorem ge_pull_open (K : Db ℓ X) (n : ℤ) (hK : ge ℓ X n K) :
    ge ℓ U n ((pull ℓ j).obj K) := by
  intro A hA f
  apply ((extendPull ℓ j h).homEquiv A K).symm.injective
  have hv := hK _ (le_extendByZero ℓ j h a A _ hA)
  exact (hv _).trans (hv _).symm

theorem openRestriction : OpenRestrictionStatement.{u} := by
  intro k _ ℓ _ X U a _ _ j _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  let h := openExtensionStable ℓ j
  exact ⟨h, isIso_extendPull_unit ℓ j h, le_extendByZero ℓ j h a,
    fun K n ↦ ⟨le_pull ℓ j K n, ge_pull_open ℓ j h a K n⟩⟩

end Langlands.Geometry.Perverse
